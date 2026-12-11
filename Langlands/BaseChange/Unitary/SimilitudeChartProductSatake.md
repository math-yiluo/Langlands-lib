# Satake transforms of external products on the chart products

The module `Langlands.BaseChange.Unitary.SimilitudeChartProductSatake` computes the product
Satake transforms of a `SimilitudeChartDatum` on external products of test functions. It
proves the clause of `ChartSatakeComparison` that external products of relative Satake norm
pairs form a product Satake norm pair: if `IsNormPair (D.relative i) (f i) (φ i)` holds for
every index `i`, then
`D.IsProductNormPair (SchwartzBruhat.piTensor f) (SchwartzBruhat.piTensor φ)`.

In Kottwitz 1986 §4 (pp. 249–250) and Clozel 1990 §6.1 (printed pp. 282–285) the groups of
the chart are products of similitude groups over the places above a prime, with spherical
functions and Satake transforms taken factor by factor. The Lean proof derives the needed
factorization from Fubini's theorem for finite products of measures.

## General facts

- `factorCharacter χ i`: the restriction of a homomorphism `χ` on a product of monoids to the
  `i`-th factor, `χ ∘ Pi.mulSingle i`.
- `map_pi_eq_prod_mulSingle`: a homomorphism `χ` from a finite product of monoids to a
  commutative monoid satisfies `χ x = ∏ i, χ (Pi.mulSingle i (x i))`. The proof is by
  induction over finite sets of indices. The factors need not be commutative.
- `piTensor_mem_biInvariant`: the external product of functions bi-invariant under
  subgroups `K i` of the factors is bi-invariant under the product subgroup
  `Subgroup.pi Set.univ K`.

## Similitude models

Let `C` be a `SimilitudeModel` over a topological ring that is Hausdorff, with `n ≠ 0`.

- `SimilitudeModel.secondCountableTopology_G`: the similitude group is second countable. The
  coefficient fields are second countable local fields, so the matrix ring and its units are
  second countable, and the similitude group embeds in the units.
- `SimilitudeModel.sigmaFinite_torusHaar`, `sigmaFinite_radicalHaar`: the Haar measures
  `torusHaar` and `radicalHaar` on the diagonal torus and the upper unipotent radical are
  sigma-finite, since these subgroups are second countable.
- `SimilitudeModel.integral_pi_satake C f χ`: for a finite family of models `C i`, test
  functions `f i` and a character `χ` of the product of the diagonal tori, the normalized
  Satake integral of `x ↦ ∏ i, f i (x i)` over the products of the tori and radicals equals
  `∏ i, (C i).satakeTransform (f i) (factorCharacter χ i)`. The proof applies Fubini's theorem
  (`integral_fintype_prod_eq_prod`) to the radical integral and then to the torus integral,
  after writing `χ t` as `∏ i, factorCharacter χ i (t i)`.

## The chart datum

For a `SimilitudeChartDatum D` with a finite index type:

- `SimilitudeChartDatum.satakeTransform₀_piTensor`, `satakeTransformₑ_piTensor`: the product
  Satake transforms `satakeTransform₀` and `satakeTransformₑ` of an external product are the
  products of the Satake transforms of the base and upper relative groups at the restricted
  characters.
- `SimilitudeChartDatum.torusNorm_mulSingle`: the product torus norm of a point supported in
  the `i`-th factor is supported in the `i`-th factor, where it is the relative torus norm.
- `SimilitudeChartDatum.factorCharacter_torusNormCharacter`: the restriction of
  `D.torusNormCharacter χ` to the `i`-th upper torus is `factorCharacter χ i` composed with
  the relative torus norm.
- `SimilitudeChartDatum.factorCharacter_unramified`: the restriction of an unramified
  character of the product torus to a factor is trivial on the torus level of that factor.
- `SimilitudeChartDatum.isProductNormPair_piTensor D f φ h`: the clause of
  `ChartSatakeComparison` stated above. Bi-invariance under `K₀` and `Kₑ` follows from
  `piTensor_mem_biInvariant`. For an unramified character `χ` of the product torus, both
  product transforms factor as above. The factors agree by the norm pair property of each
  relative group at the unramified restriction of `χ`.
