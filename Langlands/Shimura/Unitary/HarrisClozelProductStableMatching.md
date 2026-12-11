# Stable fibre matching on finite products

The module `Langlands.Shimura.Unitary.HarrisClozelProductStableMatching` (namespace
`Langlands.Shimura.HarrisClozel`) proves that the stable matching predicate
`IsStableFibreMatching` (module `HarrisClozelAbstractStableMatching`) is compatible with finite
products. If `φ i` and `f i` match stably for finitely many local data `(G i, θ i, p i, H i, j i)`,
then the product functions `x ↦ ∏ i, φ i (x i)` and `u ↦ ∏ i, f i (u i)` match stably for the
product data, with the product measures.

## Setting

The index set is `Fin m`. For each `i` the data are those of `IsStableFibreMatching`:

- a group `G i` with an endomorphism `θ i`, a point `p i` and a group `H i` with a homomorphism
  `j i : H i →* G i`;
- the hypotheses `hθ i` (`θ i` is involutive), `hp i` (`θ i` fixes `p i`), `hC i` (elements commuting
  with `p i` commute with each other), `hj i` (`j i` is a topological embedding), `hrange i` (every
  `θ i`-fixed point is in the image of `j i`) and `hjθ i` (the image of `j i` is `θ i`-fixed);
- a base point `y₀ i` of the fibre `twistedNormFibre (θ i) (p i) = {y | y θ i(y) = p i}`;
- representatives `rD i` of the twisted classes of this fibre, and representatives `rU i` of the
  conjugacy classes of `conjugateStableSet (j i) (p i)`, the points of `H i` whose image is
  conjugate to `p i`, with `j i (rU i).rep l = (gU i l)⁻¹ * p i * gU i l`.

In the main theorem every `G i` and `H i` is a Hausdorff, locally compact, second countable
topological group with its Borel σ-algebra, every `θ i` is continuous, and the measures `mG i` on
`G i` and `mG' i` on `H i` are Haar measures that are also right invariant.

## Definitions

- `piMapHom j : (∀ i, H i) →* ∀ i, G i` is the componentwise homomorphism `u ↦ (i ↦ j i (u i))`.
  The product twist is the Library's `piTwist θ` (module `PiTwistedOrbitalProduct`).
- `piConjugacyRepresentatives hΘ hY r` is a system of representatives for a twist `Θ` acting
  componentwise (`hΘ : ∀ x i, Θ x i = θ i (x i)`) on a set `Y` that is the product of sets `X i`
  (`hY`). It is built from representatives `r i` of the `X i`. Its number of representatives is
  `∏ i, (r i).count`, and representative `k` has components
  `(r i).rep (finPiFinEquiv.symm k i)` (`piConjugacyRepresentatives_rep`).
- `piFibreRepresentatives θ p rD` is this system for the product fibre
  `twistedNormFibre (piTwist θ) p`. `piStableRepresentatives j p rU` is this system, for the
  identity twist of `∀ i, H i`, on the set `conjugateStableSet (piMapHom j) p`.
- `centralizerComponent hΘ c i` is the `i`-th component of an element `c` of
  `twistedCentralizer Θ δ`, as an element of `twistedCentralizer (θ i) (δ i)`.
- `centralizerMeasurableEquiv hΘ δ` is the measurable equivalence between `twistedCentralizer Θ δ`
  and `∀ i, twistedCentralizer (θ i) (δ i)` given by the components.

## Results

Product data:

- `mem_twistedNormFibre_piTwist`, `mem_conjugateStableSet_piMapHom`: the product fibre and the
  product of the sets of points conjugate to `p` are the products of the factor sets.
- `isTwistedConjugate_pi_iff`: for a componentwise twist, two points are twisted conjugate if and
  only if all their components are.
- `piTwist_involutive`, `piTwist_fix`, `pi_commute_of_commute`, `isEmbedding_piMapHom`,
  `pi_range_of_range`, `piMapHom_fixed`: the hypotheses of `IsStableFibreMatching` for the product
  data follow from those of the factors. `piStableRepresentatives_conj` gives the conjugating
  elements `l ↦ (i ↦ gU i (finPiFinEquiv.symm l i))` of the product representatives.
- `commute_of_mem_twistedCentralizer_fibre`: the twisted centralizer of a point of the fibre is
  commutative. `commute_of_mem_centralizer_conjugateStable`: the centralizer of a point of `H`
  whose image is conjugate to `p` is commutative.

Measures:

- `isMulLeftInvariant_of_commute`, `isMulRightInvariant_of_commute`: on a commutative group, left
  and right invariance of a measure are equivalent.
- `transportOrbitSubgroupMeasure_smul`: carrying a measure along an equality of subgroups commutes
  with scaling.
- `measurableSet_centralizerBox`: the box `{c | ∀ i, centralizerComponent hΘ c i ∈ B i}` is
  measurable when every `B i` is.
- `eq_of_centralizerBox` (uniqueness): two measures on `twistedCentralizer Θ δ` are equal if each
  gives every box with measurable sides the measure `∏ i, mC i (B i)`, for the same σ-finite
  measures `mC i`.
- `centralizerBox_map`: if a measurable map `Φ` between such centralizers acts componentwise by
  measurable maps `Φi i`, and `M` gives each box the product of the `mC i`-measures of its sides,
  then `Measure.map Φ M` gives each box the product of the `Measure.map (Φi i) (mC i)`-measures of
  its sides.

Orbital integrals:

- `smul_twistedOrbitalIntegral_pi`: let `Θ` act componentwise by continuous endomorphisms `θ i`
  whose twisted centralizers at `δ i` are commutative. Let `mC i` be right invariant Haar measures
  on these centralizers and `νi i` quotient measures compatible with Haar measures `μ i` and
  `mC i`. Let `M` be a right invariant measure on `twistedCentralizer Θ δ` with the box formula
  for the `mC i`. If `ν` is compatible with `Measure.pi μ` and `c • M` (`c : ℝ≥0`), then
  `c • twistedOrbitalIntegral Θ δ ν (x ↦ ∏ i, φ i (x i)) =
  ∏ i, twistedOrbitalIntegral (θ i) (δ i) (νi i) (φ i)`.
- `sum_prod_finPiFinEquiv`: `∑ k, ∏ i, F i (finPiFinEquiv.symm k i) = ∏ i, ∑ l, F i l`.
- `isStableFibreMatching_pi` (main theorem): if `IsStableFibreMatching` holds for `φ i` and
  `f i` and every `i`, then it holds for the product data. Here the product base point is `y₀`, the
  representatives are `piFibreRepresentatives θ p rD` and `piStableRepresentatives j p rU`, the
  measures are `Measure.pi mG` and `Measure.pi mG'`, and the functions are
  `x ↦ ∏ i, φ i (x i)` and `u ↦ ∏ i, f i (u i)`.

## Proofs

`eq_of_centralizerBox`: the image of each measure under `centralizerMeasurableEquiv` agrees with
`Measure.pi mC` on boxes, so both images equal `Measure.pi mC` (`Measure.pi_eq`). The measures are
recovered by mapping back along the inverse equivalence.

`smul_twistedOrbitalIntegral_pi`: after identifying `Θ` with `piTwist θ`, the Library's finite
product formula `piOrbitalProductConclusion_holds` gives a right invariant measure `M₁` on the
twisted centralizer of `δ`. It is finite on compacts, positive on open sets and satisfies the box
formula, and it comes with a quotient measure `ν₁` compatible with `Measure.pi μ` and `M₁`, for
which the twisted orbital integral of the product function is the product of the factor integrals.
The centralizer is commutative because its components are, so `M₁` is a Haar measure. It is
regular because the centralizer is closed (`regular_of_isClosed_subgroup`). By uniqueness
`M₁ = M`, so `c • M = c • M₁`, and `IsCompatible.eq_smul_of_subgroup_smul` gives `ν₁ = c • ν`.
The claim follows from `twistedOrbitalIntegral_smul_measure`.

`isStableFibreMatching_pi`: let `mC` be a right invariant Haar measure on the twisted centralizer
of `y₀`, and let `ν k`, `ν' l` be quotient measures compatible as in the definition. The proof
proceeds in the following steps.

1. Choose Haar measures `mC₀ i` on the factor centralizers at `y₀ i`. They are right invariant
   because these centralizers are commutative.
2. Choose quotient measures `ν₀ i` compatible with `mG i` and `mC₀ i`, by the Library's
   `compatibleMeasureExists`. The measures `mG i` are regular, being Haar measures on second countable
   locally compact groups. The finite product formula at `y₀` then gives a right invariant
   measure `M₀` with the box formula for the `mC₀ i`.
3. By uniqueness of right Haar measure (`exists_eq_smul_of_isMulRightInvariant`),
   `mC = c • M₀` with `c ≠ 0`.
4. On the division side, choose quotient measures `νD i k` compatible with `mG i` and `mC₀ i`
   carried to the twisted centralizer of `(rD i).rep k`. On the unitary side, choose `νU i l`
   compatible with `mG' i` and the image of `mC₀ i` under `fibreCentralizerConjEquiv` at
   `(rU i).rep l`. The factor matchings give `∑ k` of the factor twisted orbital integrals for
   `νD i` equal to `∑ l` of the factor orbital integrals for `νU i`.
5. For a product representative `k` of the fibre, apply `smul_twistedOrbitalIntegral_pi` with
   `M = M₀` carried to the centralizer of the representative. It satisfies the box formula for
   the carried factor measures by `centralizerBox_map`, since carrying along an equality of
   subgroups is the image under the identity map (`transportOrbitSubgroupMeasure_eq_map`). The
   measure `ν k` is compatible with `c • M` because `mC = c • M₀`. This gives
   `c • TO(ν k) = ∏ i, TO_i(νD i (finPiFinEquiv.symm k i))`.
6. For a product representative `l` on the unitary side, apply the same theorem to the identity
   twists with `M` the image of `M₀` under the product `fibreCentralizerConjEquiv`. This map acts
   componentwise by the factor maps: both components have the same image under the injective
   `j i`, namely `(gU i _)⁻¹ c_i gU i _` (`fibreCentralizerConjEquiv_apply`). This gives
   `c • O(ν' l) = ∏ i, O_i(νU i (finPiFinEquiv.symm l i))`.
7. Multiply both sides of the goal by `c`. Regroup the sums of products with
   `sum_prod_finPiFinEquiv`, and apply the factor matchings.

## Scope

Only finite products indexed by `Fin m` are treated. The base point and the representatives of the
product are the products of those of the factors. For other base points or representatives, use
`IsStableFibreMatching.of_representatives`. The factor measures `mG i` and `mG' i` must be
two-sided Haar measures, which `compatibleMeasureExists` requires. The module proves no matching
for specific functions.

## Origin

Clozel (1991, §4.3, (4.14), printed p. 125) defines the stable twisted orbital integral as the sum
of twisted orbital integrals over the twisted classes with a given norm. Clozel (1991, §4.4,
(4.15)(i), printed p. 125) calls local functions associated when these stable twisted orbital
integrals equal the stable orbital integrals on the unitary group. `IsStableFibreMatching` models
this equality for abstract local data. The compatibility with finite products proved here is a
derived result about this predicate and is not stated as such by Clozel. The proof rests on the
Library's product formula for twisted orbital integrals (`piOrbitalProductConclusion_holds`,
module `PiTwistedOrbitalProduct`).
