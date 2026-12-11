-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Quantum.QuantumChannels.QuantumCernyPureTargetRefutation

open scoped CStarAlgebra ComplexOrder MatrixOrder
open D5.S3.Quantum.Foundation.FiniteStateChannel (QuantumChannel)
open D5.S3.Quantum.QuantumChannels.QuantumCernyThueMorseRefutation
  (applyWord reachable Synchronizing UniqueShortestSync)
open D5.S3.Quantum.QuantumChannels.QuantumCernyPureTargetRefutation
  (HasPureInstance qcPure claim result)

private def upstreamChannels {d : ℕ} (A : Fin 2 → PureTargetCerny.Channel d) :
    Fin 2 → QuantumChannel (Fin d) (Fin d) :=
  fun a => ⟨(A a).toCompletelyPositiveMap, (A a).trace_preserving⟩

private def targetChannels {d : ℕ} (A : Fin 2 → QuantumChannel (Fin d) (Fin d)) :
    Fin 2 → PureTargetCerny.Channel d :=
  fun a => ⟨(A a).toCompletelyPositiveMap, (A a).trace_preserving⟩

private theorem mapState_eq {d : ℕ} (A : Fin 2 → PureTargetCerny.Channel d)
    (a : Fin 2) (ρ : PureTargetCerny.DensityState d) :
    PureTargetCerny.mapState (A a) ρ = (upstreamChannels A a).mapState ρ := rfl

private theorem applyWord_eq {d : ℕ} (A : Fin 2 → PureTargetCerny.Channel d)
    (u : List (Fin 2)) (ρ : PureTargetCerny.DensityState d) :
    PureTargetCerny.applyWord A u ρ = applyWord (upstreamChannels A) u ρ := by
  induction u generalizing ρ with
  | nil => rfl
  | cons a u ih =>
    simpa only [PureTargetCerny.applyWord, applyWord, mapState_eq] using
      ih ((upstreamChannels A a).mapState ρ)

private theorem reachable_eq {d : ℕ} (A : Fin 2 → PureTargetCerny.Channel d)
    (ρ₀ : PureTargetCerny.DensityState d) :
    PureTargetCerny.reachable A ρ₀ = reachable (upstreamChannels A) ρ₀ := by
  unfold PureTargetCerny.reachable reachable
  exact congrArg Set.range (funext fun u => applyWord_eq A u ρ₀)

private theorem synchronizing_iff {d : ℕ} (A : Fin 2 → PureTargetCerny.Channel d)
    (ρ₀ : PureTargetCerny.DensityState d) (w : List (Fin 2)) :
    PureTargetCerny.Synchronizing A ρ₀ w ↔ Synchronizing (upstreamChannels A) ρ₀ w := by
  unfold PureTargetCerny.Synchronizing Synchronizing
  simp only [reachable_eq, applyWord_eq]

private theorem uniqueShortestSync_iff {d : ℕ} (A : Fin 2 → PureTargetCerny.Channel d)
    (ρ₀ : PureTargetCerny.DensityState d) (w : List (Fin 2)) :
    PureTargetCerny.UniqueShortestSync A ρ₀ w ↔
      UniqueShortestSync (upstreamChannels A) ρ₀ w := by
  unfold PureTargetCerny.UniqueShortestSync UniqueShortestSync
  simp only [synchronizing_iff]

private theorem hasPureInstance_iff (d : ℕ) (w : List (Fin 2)) :
    PureTargetCerny.HasPureInstance d w ↔ HasPureInstance d w := by
  unfold PureTargetCerny.HasPureInstance HasPureInstance
  constructor
  · rintro ⟨A, ρ₀, P, hshort, hpure, hout⟩
    refine ⟨upstreamChannels A, ρ₀, P, (uniqueShortestSync_iff A ρ₀ w).mp hshort, hpure, ?_⟩
    simpa only [reachable_eq, applyWord_eq] using hout
  · rintro ⟨A, ρ₀, P, hshort, hpure, hout⟩
    let B := targetChannels A
    have hB : upstreamChannels B = A := by
      funext a
      rfl
    refine ⟨B, ρ₀, P, (uniqueShortestSync_iff B ρ₀ w).mpr ?_, hpure, ?_⟩
    · rwa [hB]
    · simpa only [reachable_eq, applyWord_eq, hB] using hout

private theorem qcPure_eq (w : List (Fin 2)) : PureTargetCerny.qcPure w = qcPure w := by
  unfold PureTargetCerny.qcPure qcPure
  have hdims : {d : ℕ | PureTargetCerny.HasPureInstance d w} = {d : ℕ | HasPureInstance d w} :=
    Set.ext fun d => hasPureInstance_iff d w
  rw [hdims]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  unfold wishpool_target_prop
  simpa only [qcPure_eq, claim] using result
