# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A square-root bound for pure-target quantum Černý complexity

## Original statement

    In dimension $d\ge 1$, an instance consists of two completely positive trace-preserving linear maps $A_0,A_1$ on complex $d\times d$ matrices and a starting density matrix $\rho_0$. For a binary word $u=u_1\cdots u_k$, define $A_u=A_{u_k}\circ\cdots\circ A_{u_1}$. The empty word acts by the identity. The reachable set is
    $$
    R=\{A_u(\rho_0): u\in\{0,1\}^*\}.
    $$
    A word $v$ synchronizes the instance if $A_v$ is constant on $R$. A synchronizing word $w$ is the unique shortest one if every other word of length at most $|w|$ fails to synchronize the instance.
    
    For a nonempty binary word $w$, let $\mathrm{qc}_{\mathrm{pure}}(w)$ be the least dimension of an instance in which $w$ is the unique shortest synchronizing word and its common output on $R$ is a pure state. Does there exist a real constant $C$ and a positive integer $m_0$ such that for every binary word $w$ with $|w|\ge m_0$,
    $$
    \mathrm{qc}_{\mathrm{pure}}(w)\le C\sqrt{|w|}\,?
    $$

## Source or original work

    Pui Hang Lee, Pui Yee Lee and Bjørn Kjos-Hanssen, Quantum Černý complexity of binary words, arXiv:2609.40154v1 (2026). Page eight, Section Six, Open problem five, Pure-target savings. The definition starts on page one and continues on page two.

## Definitions and assumptions

    A density matrix is positive semidefinite with trace one. A pure density matrix has rank one. The empty word is included both when forming the reachable set and when testing whether the synchronizing word is shortest.
