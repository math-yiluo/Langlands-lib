# `κ`-lifts commute with normalized parabolic induction

The module `Langlands.BaseChange.CyclicInductionInducedLift` proves
`CyclicInductionInducedLiftStatement` (module
`Langlands.BaseChange.CyclicInductionParabolicLiftStatement`) by the theorem
`cyclicInductionInducedLift`. The universe parameters `u`, `v`, `uV` and `uW` vary independently
for the base field `F`, the extension `E` and the representation spaces of the `π_a` and the
`τ_a`, respectively.

## Statement

Let `E/F` be a cyclic extension of degree `d` of nonarchimedean local fields of characteristic
zero, with generator `σ₀` and a fixed `F`-basis of `E`. Let `κ` be a continuous character of
`F^×` with kernel the norms, `B = (m₁, …, m_r)` a block shape of `m > 0`, `e_a ≠ 0` with
`σ₀ e_a = (-1)^{m_a(d-1)} e_a`, `h ∈ F^×` and `e₀ = h e₁ ⋯ e_r`. For each block, suppose
`π_a` and `τ_a` are irreducible admissible representations and `π_a` is a `κ`-lift
(`IsKappaLift`) of `τ_a` for the transfer factor defined by `e_a`, with operator `A_a` and
constant `c_a`. Then the normalized product induction `π₁ × ⋯ × π_r` (from the standard upper
parabolic of shape `scaledBlockShape B d`) is a `κ`-lift of `τ₁ × ⋯ × τ_r` for the transfer
factor defined by `e₀`, with the operator `inducedKappaIntertwiner`
(`A(f)(g) = κ(det g)(A₁ ⊗ ⋯ ⊗ A_r)(f(g))`) and the constant `κ(h ε)⁻¹ c₁ ⋯ c_r`,
`ε = inductionBlockSign F B d`. The induced representations may be reducible.

The result comes from Henniart–Herb, *Automorphic induction for GL(n)*, Duke Math. J. 78
(1995), §4.6, Proposition (printed p. 150). Henniart–Lemaire, *Formules de caractères pour
l'induction automorphe*, J. reine angew. Math. 645 (2010), 3.7, Proposition (printed
pp. 58–59), makes the operator and the constant explicit.

## Proof

`cyclicInductionInducedLift` is `cyclicInductionInducedLiftReduction` (module
`Langlands.BaseChange.CyclicInductionInducedLiftReduction`, whose Markdown gives the argument)
applied to the following proofs.

- `kappaVanDijk : KappaVanDijkStatement` (the `κ`-twisted van Dijk formula), module
  `Langlands.BaseChange.KappaVanDijk`.
- `radicalConjugationPushforward : RadicalConjugationPushforwardStatement`, used over `F` and
  over `E`, module `Langlands.BaseChange.RadicalConjugationPushforward`.
- `cyclicInductionLeviTransferFactor : CyclicInductionLeviTransferFactorStatement`
  (Henniart–Lemaire 2010, 3.6), module `Langlands.BaseChange.CyclicInductionLeviTransferFactor`.
- `cyclicInductionLeviLift : CyclicInductionLeviLiftStatement` (the `κ`-lift on block Levi
  subgroups), module `Langlands.BaseChange.CyclicInductionLeviLift`.

The van Dijk formulas express the two induced trace distributions through the Levi constant
terms. Orbital descent and the comparison of transfer factors show that the constant terms
match after scaling the `F` side by `κ(h ε)` and accounting for the Haar measures. The Levi lift
then gives the trace identity with constant `κ(h ε)⁻¹ c₁ ⋯ c_r`. This argument works at the level
of test-function traces for both induced representations.
