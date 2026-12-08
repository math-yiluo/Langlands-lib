# Proof of the exchange of the forward and reverse radical integrals over `ℝ` and `ℂ`

`radicalExchange` proves `RadicalExchangeStatement` (module
`Langlands.Representation.NormalizedIntertwining.Archimedean.RadicalExchange`) through
`radicalExchangeFor F`, which proves `RadicalExchangeFor F` for every `RCLike` field `F` with
its Borel σ-algebra.

## Structure of the proof

The analytic content is `WeylCovariantExchange.integral_exchange_weylCoordinates`, stated for
the Haar probability measure `compactHaar N` on `K`, for `K` with the subspace σ-algebra of
`GL_N(F)`, and for functions covariant with a character `ρ` such that
`ρ · forwardScale = targetScale`. This module matches it with the statement.

- `commonRadicalModulus_mul_forwardScale`: `commonRadicalModulus B σ` times `forwardScale B σ`
  is `targetScale B σ`. The pairs `i < j` of blocks of `σB` split into those `σ⁻¹` keeps in order
  and those it inverts, and the three products are products of the same factors
  `orderedBlockScale (σB) (permutedLevi B σ m) i j` over these sets
  (`Fintype.prod_subtype_mul_prod_subtype`).
- `conj_commonRadicalPoint_mem`: a common radical point `a(z)` satisfies `w a(z) w⁻¹ ∈ U_{σB}`,
  and it lies in `U_B` (`WeylRadicalMeasures.commonRadicalPoint_mem_source`). So the invariance
  of `Ψ` under the common radical in the statement gives `Ψ(a(z) g) = Ψ(g)`.
- `forwardRadicalPoint_eq_inversionRadical`, `reverseRadicalPoint_eq_inversionRadical`: the
  forward and reverse radical points are `w⁻¹ n(x) w` and `t⁻¹ n'(y) t`.
- `integral_exchange_haar`: the exchange for an additive Haar measure `μ` on `F` (on every
  radical coordinate) and an arbitrary Haar measure `μK` on `K`. On the compact
  group `K`, `μK = c · compactHaar N` with `c > 0`
  (`MeasureTheory.Measure.isMulInvariant_eq_smul_of_compactSpace`), so both sides are multiplied
  by `c` and integrability transfers. Additive Haar measures on `F` are invariant under
  negation, as the exchange requires.
- `borel_unitaryCompact_eq`: the Borel σ-algebra of `K` used in the statement is the subspace
  σ-algebra (`BorelSpace.measurable_eq`). `radicalExchangeFor` restates the claim for an
  arbitrary σ-algebra on `K` equal to the subspace one, substitutes, and applies
  `integral_exchange_haar` with `ρ = commonRadicalModulus B σ`, rewriting the points pointwise.

## Supporting modules

The proof uses the following modules, listed from the generic integration lemmas to the
exchange; each has its own page.

- `Langlands.Representation.Archimedean.CoordinateIwasawaExchange`,
  `Langlands.Representation.Archimedean.StageIwasawa`,
  `Langlands.Representation.Archimedean.TriangularCoordinates`: generic coordinate exchange,
  passage of an Iwasawa formula through a Levi subgroup, Haar measure of the triangular group.
- `…Archimedean.WeylGeometry`, `…WeylRadicalTransport`, `…WeylRadicalMeasures`,
  `…RectangularScaling`, `…LeviConjugationScaling`, `…SingletonRefinement` (prefix
  `Langlands.Representation.NormalizedIntertwining.Archimedean`): Weyl representatives, radical
  coordinates and their measures, scaling under Levi conjugation, singleton coordinates.
- `…BorelBlockIwasawa`, `…LeviBlockIwasawa`, `…ParabolicIwasawa`, `…WeylParabolicIwasawa`:
  Haar measure of `GL_N(F)` in Borel, Levi and parabolic coordinates, with a constant that does
  not depend on the block shape, and for the Weyl-conjugated parabolic.
- `…SourceRadicalStandard`: the source and target radical measures in standard coordinates.
- `…LeviNormalizer`, `…LeviInvariantExchange`: the exchange for Levi-invariant functions.
- `…ParabolicNormalizer`, `…WeylCovariantExchange`: the covariant cutoff and the exchange for
  covariant functions.
