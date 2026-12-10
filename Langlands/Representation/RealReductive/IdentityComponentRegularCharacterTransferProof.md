# Regular character functions on the identity component of a connected `⁰G`

The module `IdentityComponentRegularCharacterTransferProof` proves
`IdentityComponentRegularCharacterTransferStatement R`
(stated in `LimitOfDiscreteSeriesCartanNumeratorReductionStatement`) for every real reductive
group `R`, as `identityComponentRegularCharacterTransfer`. On the way it proves facts about the
real reductive structure `R.identityComponent` on the identity component `H⁰` of a group `H`.

## Facts about the identity component

For a real reductive group `R` on `H`:

- `mem_connectedComponentOfOne_of_connectedSpace`: if `H` is connected, every element lies in
  `H⁰`; `identityComponentContinuousMulEquiv` is then the inclusion `H⁰ → H` as an isomorphism
  of topological groups. `topSubgroupContinuousMulEquiv S hS` is the inclusion of a subgroup
  `S` containing every element, as an isomorphism of topological groups.
- `identityComponentLieEquiv`: the Lie algebras of `R.identityComponent` and of `R` are the
  same subspace of `𝔸` (`identityComponent_lieAlgebra`), so they are linearly equivalent by
  the identity of `𝔸`; `coe_identityComponent_exp`: the exponential maps agree under this
  equivalence (both are `X ↦ exp X` in `𝔸ˣ`, and the embedding into `𝔸ˣ` is injective).
- `weylDiscriminantCoefficients_identityComponent` and `isRegular_identityComponent_iff`:
  `y ∈ H⁰` is regular for `R.identityComponent` if and only if it is regular for `R`. The
  coefficients of `det((t + 1) − Ad y)` agree because the characteristic polynomials of `Ad y`
  agree (`Bridge.charpoly_identityComponent_adjoint`). The index of the Weyl discriminant is the
  least `j` whose coefficient is nonzero somewhere on the identity component; this condition is
  the same for `H⁰` (which is connected) and for `H`.
- `contMDiff_of_identityComponent`: if `H` is connected and `f` is smooth on `H⁰` for the
  exponential charts of `R.identityComponent`, then `h ↦ f(h)` is smooth on `H` for those of
  `R`. Smoothness at `m` is smoothness at `0` of `Y ↦ f(m exp Y)`
  (`contMDiffAt_iff_contDiffAt_mul_exp`), and the two functions of `Y` differ by the linear
  equivalence of the Lie algebras.

## The proof of the transfer

Let `R` have connected real points, `R₀ = R.zeroReductive hR`, `⁰G` be connected, `G' = (⁰G)⁰`
with the structure `R' = R₀.identityComponent`, and `⁰G'` the group `⁰(G')`.

1. `⁰G' = G'`: a continuous homomorphism `χ' : G' → ℝˣ` gives the continuous homomorphism
   `χ' ∘ ι⁻¹` on `⁰G`, where `ι : G' → ⁰G` is the inclusion (an isomorphism because `⁰G` is
   connected), and every element of `⁰G` lies in `⁰(⁰G)` (`mem_zeroGroup_zeroReductive`).
   So the inclusion `e : ⁰G' → G' → ⁰G` is an isomorphism of topological groups.
2. The measure on `⁰G'` is `μ' = e⁻¹_* μ`, a Haar measure (`MulEquiv.isHaarMeasure_map`); the
   character of the split component of `G'` is `1`. Integrals and integrability over `⁰G'`
   against `μ'` are those over `⁰G` against `μ` of the composite with `e⁻¹`
   (`MeasurableEmbedding.integral_map`, `MeasurableEmbedding.integrable_map_iff`).
3. A test function `f'` of `R'` gives `f₀ = f' ∘ ι⁻¹` on `⁰G`, a test function of `R₀` for the
   trivial character: it is smooth (`contMDiff_of_identityComponent`), compactly supported on
   `⁰(⁰G)` (composition with a homeomorphism), and the split component of `⁰G` is trivial
   (`zeroReductive_splitComponent`). By `existsUnique_restrict_eq`, `f₀` is the restriction to
   `⁰G` of a test function `f` of `R` for `χ`.
4. The function `Θ ∘ e` is continuous on the regular set of `⁰G'`, as `e` maps it into the
   regular set of `⁰G` (`isRegular_identityComponent_iff` for `R₀`, then
   `isRegular_zeroReductive_iff`). The integrability of `f' (Θ ∘ e)` against `μ'`, its integral,
   and the integrated operator of `f'` in the restriction of `δ` to `G'` are, by step 2, those of
   `f Θ` against `μ` and of `f` in `δ` on `⁰G`. So the trace identity of `Θ` for `f` gives the
   trace identity of `Θ ∘ e` for `f'`.

The hypothesis that `A_G` acts on `δ` by `χ⁻¹` is not used.
