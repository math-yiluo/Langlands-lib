# `κ`-lifts of generic unitary representations from the lifts of discrete series

The module `Langlands.BaseChange.CyclicInductionGenericUnitaryLiftReduction`
defines the proposition

```text
CyclicInductionGenericUnitaryLiftReductionStatement :=
  CyclicInductionDiscreteSeriesLiftStatement.{u, v, uV, max v uW} →
  CyclicInductionDiscreteSeriesTemperedStatement.{u, v, uV, max v uW} →
  CyclicInductionGaloisRegularLiftStatement.{u, v, uV, max v uW} →
  Classification.LocalFieldUnitaryGenericExhaustionStatement.{v, uW} →
  Classification.LocalFieldSquareIntegrablePairIrreducibilityStatement.{v, max v uW} →
  Classification.LocalFieldTemperedHermitianProductUnitarityStatement.{u, uV} →
  CyclicInductionGenericUnitaryLiftStatement.{u, v, uV, uW}
```

and proves it as `cyclicInductionGenericUnitaryLift_of_inputs`. The six
premises are open inputs of the reduction; the module proves none of them.
The universes are those of the base field (`u`), of the extension (`v`), of
the spaces of the lifts of the blocks (`uV`) and of the space of the given
representation (`uW`); `max v uW` is the universe of the square-integrable
blocks given by the exhaustion statement.

The argument is that of Henniart–Lemaire (2010), 2.9 (printed pp. 52–53),
and of the route note `notes/harris/restricted-cyclic-inputs-route.md`
(R2, K6, item 5): a generic unitary representation is a product
`η₁ν^{s₁} × ⋯ × η_rν^{s_r}` with `|s_a| < 1/2`, its blocks are Galois-regular,
and Henniart–Herb's Theorem 5.6 applies to the lifts of the `η_a` twisted
by `ν^{s_a}`.

## The proof

Let `τ` be an admissible unitarizable representation of `GL_m(E)`, generic
for some character `ψ`, in the setting of the statement.

1. `CharZero E` follows from `CharZero F`. The exhaustion statement gives a
   block shape `B` of `m`, irreducible square-integrable `η_a`, real `s_a` with
   `|s_a| < 1/2`, a Hermitian symmetric family `(η_a, s_a)` and an isomorphism
   `τ ≅ η₁ν^{s₁} × ⋯ × η_rν^{s_r}`.
2. For every rank `n` choose `ef n ≠ 0` with
   `σ₀ (ef n) = (-1)^{n(d-1)} ef n` (`exists_ne_zero_sign_eigenvector`), and
   `h ∈ Fˣ` with `e₀ = h ∏_a ef(m_a)` (`exists_unit_mul_prod_eq`).
3. `exists_consistent_kappaLifts` (proved in this module) chooses
   `κ`-lifts `π_a` of the `η_a`, irreducible and admissible, for the transfer
   factors defined by `ef(m_a)`, such that the family `(π_a, s_a)` is again
   Hermitian symmetric. It applies `CyclicInductionDiscreteSeriesLiftStatement`
   to one representative of each class of the relation `RankEquivalent`
   (the smallest index in the class) and transports that lift to the other
   indices of the class along the equality of ranks and the isomorphism of
   blocks (`isKappaLift_comp_reindex`, `isKappaLift_of_equiv_left`). Blocks
   paired by the Hermitian symmetry of `(η_a, s_a)` are in the same class, so
   their lifts are transports of the same representation, and are isomorphic
   (`nonempty_equiv_comp_reindex_of_eq`).
4. `CyclicInductionDiscreteSeriesTemperedStatement` makes each `π_a`
   tempered.
5. `IsKappaLift.realPowerTwist` (Henniart–Herb 4.5 (b), proved in
   `Langlands/BaseChange/CyclicInductionTwistLiftProof.lean`) makes
   `π_aν^{s_a}` a `κ`-lift of `η_aν^{s_a}`, with the same operator and
   constant. The twists are admissible and irreducible, and `η_aν^{s_a}` is
   essentially square-integrable.
6. `τ` is irreducible, since `Whittaker.IsGeneric` includes irreducibility,
   so `η₁ν^{s₁} × ⋯ × η_rν^{s_r}` is irreducible.
7. Galois regularity (`IsGaloisRegularFamily`): for blocks `a ≠ b` and
   `k < d`, the conjugate of `η_bν^{s_b}` by `σ₀^k` is `η'ν^{s_b}` with
   `η' = η_b ∘ σ₀^k` irreducible and square-integrable
   (`realPowerTwist_comp_entrywiseAut`, `isIrreducible_comp_continuousMulEquiv_iff`,
   `isSquareIntegrable_comp_continuousMulEquiv_of`): the Galois conjugate has
   the same exponent `s_b`. Since `|s_a - s_b| < 1`,
   `LocalFieldSquareIntegrablePairIrreducibilityStatement` gives the
   irreducibility of `η_aν^{s_a} × η'ν^{s_b}`: linked segments have centres at
   distance at least `1`, and a Galois conjugate of a segment has the same
   centre.
8. `CyclicInductionGaloisRegularLiftStatement` (Henniart–Herb 5.6), with the
   elements `ef(m_a)` and `h`, gives that `π = π₁ν^{s₁} × ⋯ × π_rν^{s_r}`
   (normalized induction from the standard parabolic subgroup of type
   `(m₁d, …, m_rd)`) is irreducible, generic and a `κ`-lift of
   `η₁ν^{s₁} × ⋯ × η_rν^{s_r}` for the transfer factor defined by `e₀`.
9. `LocalFieldTemperedHermitianProductUnitarityStatement`, applied to the
   tempered `π_a` and the Hermitian symmetric exponents, makes `π`
   unitarizable.
10. `isKappaLift_of_equiv_left` transports the lift along
    `τ ≅ η₁ν^{s₁} × ⋯ × η_rν^{s_r}`, which gives the conclusion of
    `CyclicInductionGenericUnitaryLiftStatement`, with the space of `π` in
    `Type (max u uV)`.

The auxiliary results are in
`Langlands/BaseChange/CyclicInductionGenericUnitaryLiftHelpers.lean`.

## Sources

- G. Henniart and B. Lemaire, *Formules de caractères pour l'induction
  automorphe*, J. reine angew. Math. 645 (2010), 41–84, 2.9, printed
  pp. 52–53. `henniart-lemaire-2010-formules-caracteres-induction-automorphe`,
  SHA-256 `3606008fe60d58b356d08fec0d16a412bcc3c2cda25bc50510ddf5321ee5251e`.
- G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local
  non-archimedean fields)*, Duke Math. J. 78 (1995), 131–192, 2.3–2.4,
  printed p. 137; 4.5 (b), printed p. 149; Theorem 5.6, printed p. 153.
  `henniart-herb-1995-induction`, SHA-256
  `5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.
