# `κ`-lifts of generic unitary representations with nonvanishing twisted trace: reduction

The module
`Langlands.BaseChange.CyclicInductionGenericUnitaryNonvanishingLiftReduction`
defines

```text
CyclicInductionGenericUnitaryNonvanishingLiftReductionStatement :=
  CyclicInductionDiscreteSeriesLiftStatement.{u, v, uV, max v uW} →
  CyclicInductionInducedLiftStatement.{u, v, uV, max v uW} →
  InducedKappaTwistedCharacterNonvanishingStatement.{u, uV} →
  Classification.LocalFieldUnitaryGenericExhaustionStatement.{v, uW} →
  CyclicInductionGenericUnitaryNonvanishingLiftStatement.{u, v, uV, uW}
```

and proves it as `cyclicInductionGenericUnitaryNonvanishingLift_of_inputs`.
The four premises are open inputs of the reduction; the module proves none
of them. The universes are those of the base field (`u`), of the extension
(`v`), of the spaces of the lifts of the blocks (`uV`) and of the space of
the given representation (`uW`); `max v uW` is the universe of the
square-integrable blocks given by the exhaustion statement. Neither
Henniart–Herb's Theorem 5.6, nor the temperedness of the lifts of discrete
series, nor Tadić's unitarity is used.

## The proof

Let `τ` be an admissible unitarizable representation of `GL_m(E)`, generic
for some character, in the setting of the statement.

1. `CharZero E` follows from `CharZero F`. The exhaustion statement gives a
   block shape `B` of `m`, irreducible square-integrable `η_a`, real `s_a` and
   an isomorphism `τ ≅ η₁ν^{s₁} × ⋯ × η_rν^{s_r}`; the bounds on `s_a` and the
   Hermitian symmetry are not used.
2. For every rank `n` choose `ef n ≠ 0` with
   `σ₀ (ef n) = (-1)^{n(d-1)} ef n` (`exists_ne_zero_sign_eigenvector`), and
   `h ∈ Fˣ` with `e₀ = h ∏_a ef(m_a)` (`exists_unit_mul_prod_eq`), from
   `Langlands/BaseChange/CyclicInductionGenericUnitaryLiftHelpers.lean`.
3. `CyclicInductionDiscreteSeriesLiftStatement` gives for each block an
   irreducible admissible `κ`-lift `π_a` of `η_a`, for the transfer factor
   defined by `ef(m_a)`, with operator `A_a` and constant `c_a`.
   `IsKappaLift.realPowerTwist` (Henniart–Herb 4.5 (b), proved in
   `Langlands/BaseChange/CyclicInductionTwistLiftProof.lean`) makes
   `π_aν^{s_a}` a `κ`-lift of `η_aν^{s_a}` with the same `A_a` and `c_a`. The
   twists are admissible (open kernels of `ν^s`) and irreducible
   (`isIrreducible_twist_iff`).
4. `CyclicInductionInducedLiftStatement` makes
   `π = π₁ν^{s₁} × ⋯ × π_rν^{s_r}` (normalized induction from the standard
   parabolic subgroup of type `(m₁d, …, m_rd)`), with the induced operator
   `inducedKappaIntertwiner`, a `κ`-lift of `η₁ν^{s₁} × ⋯ × η_rν^{s_r}` for the
   transfer factor defined by `e₀`, and `isKappaLift_of_equiv_left`
   transports it to `τ`.
5. `InducedKappaTwistedCharacterNonvanishingStatement`, applied to the
   irreducible blocks `π_aν^{s_a}` with their `κ`-intertwiners `A_a` (part of
   `IsKappaLift`) and to `md > 0`, gives for every Haar measure a test
   function with regular support on which the twisted distribution of `π`
   for the same operator is not zero.

## Sources

- G. Henniart and B. Lemaire, *Formules de caractères pour l'induction
  automorphe*, J. reine angew. Math. 645 (2010), 41–84, 2.9, printed
  pp. 52–53, and 4.10, printed p. 77.
  `henniart-lemaire-2010-formules-caracteres-induction-automorphe`,
  SHA-256 `3606008fe60d58b356d08fec0d16a412bcc3c2cda25bc50510ddf5321ee5251e`.
- G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local
  non-archimedean fields)*, Duke Math. J. 78 (1995), 131–192, 2.3, printed
  p. 137; 4.5 (b) and 4.6, printed pp. 149–150.
  `henniart-herb-1995-induction`, SHA-256
  `5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.
