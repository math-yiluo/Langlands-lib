# The opposite two-block composition for essentially square-integrable blocks

Let `π₀`, `π₁` be irreducible, generic, essentially square-integrable representations of
`GL_(m+1)(F)` and `GL_(n+1)(F)` with central characters `ω₀`, `ω₁`, and
`π = twoBlockFactors π₀ π₁`. Let `ν` be a σ-finite Haar measure on `F`, and `C₁`, `C₂` the
Levi-stabilized Shahidi local coefficients (`IsLeviShahidiLocalCoefficient`) of `(π₀, π₁)`
and `(π₁, π₀)` for the product measures of `ν`. Suppose `C₁ = ω₁(-1)^(m+1) G₁` and
`C₂ = ω₀(-1)^(n+1) G₂` for rational functions `G₁`, `G₂`.

## Main result

`leviOppositeComposition_of_essentiallySquareIntegrable`: for unnormalized presentations
`M₁`, `M₂` of the two opposite intertwiners for `ν` (`IsUnnormalizedPresentation`), there
is a nonempty open set `U` of parameters with the following property. At every `s ∈ U`
where `M₁` is regular at `s` and `M₂` at `τ s`,
`G₂(q^{-(s₁-s₀)}) G₁(q^{-(s₀-s₁)}) · M₂(τ s) ∘ M₁(s)` is the identity map
`inducedIdentity` (`OppositeCompositionIsScalar`).

## Auxiliary results

- `canonicalProductInduced_whittakerType`, `twistedPairInduced_whittakerType` and
  `shahidiTwistedPairInduced_whittakerType`: the normalized induction of blocks of
  Whittaker type is of Whittaker type. In particular this holds for the two-block
  induction of `ρ₁ |det|^{z/2}` and `ρ₂ |det|^{-z/2}`, also read with Shahidi's twisted
  pair. The proofs apply `normalizedProductWhittakerType` (module
  `RankinSelberg/NormalizedProductWhittakerTypeProof`), the heredity of Whittaker type under
  normalized induction.
- `strip_of_pair`: for two blocks, the condition `|Re(s₀ - s₁) + (e₀ - e₁)| < 1` gives the
  pairwise strip condition of `essentiallySquareIntegrable_induced_irreducible` (module
  `CocycleEssentialStrip`).
- `exists_isOpen_strip_eval_ne_zero`: for a real `c` and nonzero polynomials `P₁`, `P₂`, a
  nonempty open set of parameters in the strip `|Re(s₀ - s₁) + c| < 1` on which
  `P₁(q^{-(s₀-s₁)}) ≠ 0` and `P₂(q^{-(s₁-s₀)}) ≠ 0`. The zero sets of the polynomial
  evaluations are closed with dense complements (`isOpen_dense_eval_pair_ne_zero`).
- `ratFunc_eval_smul`, `ratFunc_num_div_denom`: evaluation of rational functions.
- `linearMap_comp_equiv_ne_zero` and `leviSourceFunctional_ne_zero`: the source functional
  of module `CocycleLeviContinuation` is nonzero at every parameter when the functionals
  `J z` take the value one on a family of vectors.

## Proof of the main result

Whittaker functionals `ℓ₀`, `ℓ₁` of the blocks are nonzero because the blocks are generic.
`balancedShahidiJacquetAnalytic` (module `CocycleShahidiJacquet`) provides the
extended Jacquet functionals `J z`, `J' z` of both orderings. They are analytic on flat
families, agree with the Jacquet integrals on cell vectors, and `J z` takes the value one
on a family of vectors. Write the blocks as `|det|^(e_i)` times square-integrable
representations. Then `U` is the open set of `exists_isOpen_strip_eval_ne_zero` for
`c = e₀ - e₁` and the polynomials `C₁.denom · G₁.denom` and `C₂.denom · G₂.denom`. At
`s ∈ U` the induced representation is irreducible
(`essentiallySquareIntegrable_induced_irreducible`), and all denominators are nonzero.
`leviOppositeCompositionIsScalar` (module `CocycleLeviScalar`) gives the scalar
`ω₁(-1)^(-(m+1)) C₂(q^{-(s₁-s₀)}) · ω₀(-1)^(-(n+1)) C₁(q^{-(s₀-s₁)})`. Substituting
`C₁ = ω₁(-1)^(m+1) G₁` and `C₂ = ω₀(-1)^(n+1) G₂`, the central-character signs cancel and
the scalar is `G₂(q^{-(s₁-s₀)}) G₁(q^{-(s₀-s₁)})`.

## Source

F. Shahidi, *Fourier transforms of intertwining operators and Plancherel measures for
GL(n)* (1984): Section 6, printed page 106, defines the Plancherel constant through the
composition of the two opposite operators. The proof of Theorem 6.1, display (6.1.1),
printed page 107, expresses it through the two local coefficients, for irreducible
unitary non-degenerate representations. Theorem 5.1, printed page 103, compares each
local coefficient with a pair gamma factor, with the sign `ω(-1)` that cancels here. The
blocks here are essentially square-integrable, so they may be twisted by real powers of
`|det|`; these twists move the irreducibility strip, and the same local-coefficient
calculation applies.
