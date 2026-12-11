import Mathlib

open scoped CStarAlgebra ComplexOrder MatrixOrder

abbrev PureTargetCerny.DensityState (d : ℕ) :=
  {ρ : CStarMatrix (Fin d) (Fin d) ℂ // 0 ≤ ρ ∧ Matrix.trace ρ = 1}

structure PureTargetCerny.Channel (d : ℕ) where
  toCompletelyPositiveMap :
    CompletelyPositiveMap (CStarMatrix (Fin d) (Fin d) ℂ) (CStarMatrix (Fin d) (Fin d) ℂ)
  trace_preserving : ∀ ρ : CStarMatrix (Fin d) (Fin d) ℂ,
    Matrix.trace (toCompletelyPositiveMap ρ) = Matrix.trace ρ

noncomputable def PureTargetCerny.mapState {d : ℕ} (channel : PureTargetCerny.Channel d)
    (ρ : PureTargetCerny.DensityState d) : PureTargetCerny.DensityState d :=
  ⟨channel.toCompletelyPositiveMap ρ.1, map_nonneg channel.toCompletelyPositiveMap ρ.2.1,
    (channel.trace_preserving ρ.1).trans ρ.2.2⟩

noncomputable def PureTargetCerny.applyWord {d : ℕ} (A : Fin 2 → PureTargetCerny.Channel d) :
    List (Fin 2) → PureTargetCerny.DensityState d → PureTargetCerny.DensityState d
  | [], ρ => ρ
  | a :: u, ρ => PureTargetCerny.applyWord A u (PureTargetCerny.mapState (A a) ρ)

def PureTargetCerny.reachable {d : ℕ} (A : Fin 2 → PureTargetCerny.Channel d)
    (ρ₀ : PureTargetCerny.DensityState d) : Set (PureTargetCerny.DensityState d) :=
  Set.range fun u => PureTargetCerny.applyWord A u ρ₀

def PureTargetCerny.Synchronizing {d : ℕ} (A : Fin 2 → PureTargetCerny.Channel d)
    (ρ₀ : PureTargetCerny.DensityState d) (w : List (Fin 2)) : Prop :=
  ∃ ρ₁ : PureTargetCerny.DensityState d, ∀ ρ ∈ PureTargetCerny.reachable A ρ₀,
    PureTargetCerny.applyWord A w ρ = ρ₁

def PureTargetCerny.UniqueShortestSync {d : ℕ} (A : Fin 2 → PureTargetCerny.Channel d)
    (ρ₀ : PureTargetCerny.DensityState d) (w : List (Fin 2)) : Prop :=
  PureTargetCerny.Synchronizing A ρ₀ w ∧
    ∀ u : List (Fin 2), u.length ≤ w.length → u ≠ w →
      ¬ PureTargetCerny.Synchronizing A ρ₀ u

def PureTargetCerny.IsPure {d : ℕ} (ρ : PureTargetCerny.DensityState d) : Prop :=
  ∃ v : Fin d → ℂ, ρ.1 = CStarMatrix.ofMatrix (Matrix.vecMulVec v (star v))

def PureTargetCerny.HasPureInstance (d : ℕ) (w : List (Fin 2)) : Prop :=
  ∃ (A : Fin 2 → PureTargetCerny.Channel d) (ρ₀ P : PureTargetCerny.DensityState d),
    PureTargetCerny.UniqueShortestSync A ρ₀ w ∧ PureTargetCerny.IsPure P ∧
      ∀ ρ ∈ PureTargetCerny.reachable A ρ₀, PureTargetCerny.applyWord A w ρ = P

noncomputable def PureTargetCerny.qcPure (w : List (Fin 2)) : ℕ :=
  sInf {d : ℕ | PureTargetCerny.HasPureInstance d w}

def wishpool_target_prop : Prop :=
  ∃ C : ℝ, ∃ m₀ : ℕ, ∀ w : List (Fin 2),
    m₀ ≤ w.length → (PureTargetCerny.qcPure w : ℝ) ≤ C * Real.sqrt (w.length : ℝ)
