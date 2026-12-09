# Self-dual measures and unit Haar measures on finite products of algebras: proof

The theorem `Langlands.HarmonicAnalysis.UnitConjugation.selfDualPi` proves the proposition
`SelfDualPiStatement.{u₁, u₂, u₃, u₄}` of the module
`Langlands.HarmonicAnalysis.UnitConjugation.SelfDualPiStatement`. Let `F` be a nonarchimedean
local field and `C i`, for `i` in a finite type, finite-dimensional `F`-algebras with their
module topologies and Borel σ-algebras.

1. For a nontrivial unitary character `ψ` and symmetric nondegenerate bilinear forms `B i`,
   `pairingSelfDualMeasure ψ (piBilinForm B)` is `Measure.pi` of the measures
   `pairingSelfDualMeasure ψ (B i)`.
2. For additive Haar measures `μ i`, the isomorphism `MulEquiv.piUnits : (∏ C i)ˣ ≃* ∏ (C i)ˣ`
   carries `unitHaarOfAdditive (∏ C i) (Measure.pi μ)` to `Measure.pi` of the measures
   `unitHaarOfAdditive (C i) (μ i)`.
3. The same holds for two algebras with `prodBilinForm`, `Measure.prod` and
   `MulEquiv.prodUnits`.

On σ-finiteness: the self-dual formulas do not use the statement's σ-finiteness hypotheses on
the self-dual measures of the factors. They infer σ-finiteness from the fact that these
measures are Haar measures on second countable locally compact groups. The unit formulas use
the given σ-finiteness of the additive measures `μ i` (respectively `μ₁` and `μ₂`). From it both
unit proofs derive σ-finiteness of the comaps along `Units.val`
(`sigmaFinite_comap_of_measurableEmbedding`). The finite-family proof additionally derives
σ-finiteness of the factor measures with density, that is of the unit Haar measures of the
factors (`sigmaFinite_unitHaarOfAdditive`), which `pi_withDensity` requires; the binary proof
does not need it. The statement's hypotheses that the unit Haar measures of the factors are
σ-finite are not used. The general results below are stated with the hypotheses they use; the
statement is their specialisation.

## Self-dual measures

`eq_selfDualMeasure_of_apply_zero` is a criterion for the self-dual measure. Let `X` be a
locally compact, second countable commutative topological additive group with a
`CompactOpenExhaustion X` instance and its Borel σ-algebra. Let `e` be a self-dual bicharacter
on `X` (`IsSelfDualBicharacter`) and `μ` an additive Haar measure on `X`. By
`bicharacterFourier_bicharacterFourier_eq`, applying the Fourier transform twice multiplies
`x ↦ φ(-x)` by a constant `C(μ)`, for every Schwartz–Bruhat function `φ`. If this double
transform takes the value `φ(0)` at `0` for one Schwartz–Bruhat function with `φ(0) ≠ 0`,
then `C(μ) = 1`, and `eq_selfDualMeasure_iff` gives `μ = selfDualMeasure e`.

`bicharacterFourier_piBilinForm` computes the Fourier transform of a product function. For
σ-finite measures `ν i` and functions `f i`, take the transform for `Measure.pi ν` and the
bicharacter `pairingCharacter ψ (piBilinForm B)` of `y ↦ ∏ i, f i (y i)`. It is
`x ↦ ∏ i, ℱ_i (f i) (x i)`, where `ℱ_i` is the transform for `ν i` and
`pairingCharacter ψ (B i)`. The bicharacter is `ψ(∑ i, B i (x i) (y i))`, which is the product
of the `ψ(B i (x i) (y i))` because `ψ` is additive (by induction over finite sets). The
integral of a product of functions of the coordinates is the product of the integrals
(Mathlib's `integral_fintype_prod_eq_prod`). `bicharacterFourier_prodBilinForm` is the binary
version, for σ-finite measures `ν₁` and `ν₂`, using `prodBilinForm_apply`,
`AddChar.map_add_eq_mul` and `integral_prod_mul`. Of these Mathlib formulas,
`integral_fintype_prod_eq_prod` assumes σ-finite factor measures and `integral_prod_mul`
assumes s-finite factor measures.

`pairingSelfDualMeasure_pi` proves assertion 1 for modules `C i` with their module topologies
and Borel σ-algebras.

- The space `∏ C i` is finite-dimensional with the module topology (`IsModuleTopology.instPi`).
  So `IsFiniteDimensionalOverLocalField` holds for it and for each `C i`. This supplies
  `CompactOpenExhaustion` instances, local compactness and second countability.
- `piBilinForm B` is symmetric, since each `B i` is. It is nondegenerate: pairing `x` with
  `Pi.single i c` gives `B i (x i) c`. By `isSelfDualBicharacter_pairingCharacter`, the
  bicharacters of `piBilinForm B` and of each `B i` are self-dual. The measures
  `pairingSelfDualMeasure ψ (B i)` are therefore additive Haar measures
  (`isAddHaarMeasure_selfDualMeasure`), and so is their product.
- Applying `CompactOpenExhaustion.exists_superset` to the empty set gives compact open additive
  subgroups `L i` of `C i`. Let `f i` be the indicator of `L i`. Then
  `y ↦ ∏ i, f i (y i)` is the indicator of the compact open subgroup `AddSubgroup.pi univ L`.
  So it is a Schwartz–Bruhat function (`indicator_one_mem_schwartzBruhatSubmodule`), with value
  `1` at `0`.
- Applying `bicharacterFourier_piBilinForm` twice, the double transform of this function at `0`
  is the product of the double transforms of the `f i` at `0`. Each factor is `f i 0 = 1`, by
  `bicharacterFourier_bicharacterFourier_selfDualMeasure`. The criterion above then
  identifies the product measure with the self-dual measure of `piBilinForm B`.

`pairingSelfDualMeasure_prod` proves the binary case in the same way. It uses the indicator of
`L₁.prod L₂` and `bicharacterFourier_prodBilinForm`.

## Unit Haar measures

`unitHaarOfAdditive C μ` is the restriction `μ.comap Units.val` with density
`g ↦ (distribHaarChar C g)⁻¹`.

Products of densities.

- `lintegral_fin_nat_prod_eq_prod` and `lintegral_fintype_prod_eq_prod` are Tonelli's theorem
  for `∏ i, f i (x i)` with nonnegative measurable `f i` and σ-finite measures. They are the
  `lintegral` analogues of Mathlib's `integral_fin_nat_prod_eq_prod` and
  `integral_fintype_prod_eq_prod`, proved the same way: induction along
  `measurePreserving_piFinSuccAbove` with `lintegral_prod_mul`, then transport along
  `Fintype.equivFin`.
- `pi_withDensity` concerns σ-finite measures `ν i` and measurable densities `g i` for which
  the measures `(ν i).withDensity (g i)` are σ-finite. It says that `Measure.pi` of these
  measures is `(Measure.pi ν).withDensity (y ↦ ∏ i, g i (y i))`. Both sides give the same
  value on boxes: the indicator of a box times the product density is the product of the
  indicators of the sides times the densities, and the Tonelli formula applies.
  `Measure.pi_eq` then identifies them.
- `map_withDensity_measurableEquiv` transports a measure with density along a measurable
  equivalence.
- `sigmaFinite_comap_of_measurableEmbedding` says the pullback of a σ-finite measure along a
  measurable embedding is σ-finite.

The modulus.

- `eventually_distribHaarChar_eq_one`: let `C` be a locally compact topological ring with a
  compact open additive subgroup `L`. Units close to `1` map `L` onto itself, so their modulus
  `distribHaarChar` is `1` (`distribHaarChar_eq_of_measure_smul_eq_mul`).
- `isLocallyConstant_distribHaarChar`: for such `C`, since `distribHaarChar` is
  multiplicative, it is locally constant on `Cˣ`.
- `measurable_inv_distribHaarChar` assumes, for a locally compact topological ring `C`, an
  instance `CompactOpenExhaustion C` and the Borel σ-algebra on `Cˣ`. It says that the density
  `g ↦ (distribHaarChar C g)⁻¹` is measurable. The proof applies
  `CompactOpenExhaustion.exists_superset` to the empty set to obtain one compact open additive
  subgroup `L`. Then `distribHaarChar` is locally constant, hence continuous, by the previous
  item.
- `sigmaFinite_unitHaarOfAdditive`: for a locally compact topological ring `C`, a σ-finite
  measure `μ` on `C` and a measurable embedding `Units.val`, the measure
  `unitHaarOfAdditive C μ` is σ-finite. The comap is σ-finite
  (`sigmaFinite_comap_of_measurableEmbedding`) and the density takes finite values, since
  `distribHaarChar` is positive (`SigmaFinite.withDensity_of_ne_top'`). This lemma assumes no
  `CompactOpenExhaustion` instance.
- `distribHaarChar_pi`: on a finite product of second countable locally compact topological
  rings (whose product is locally compact), the modulus of `u` is the product of the moduli
  of its components `MulEquiv.piUnits u i`. Left multiplication by `u` maps a box `∏ K i` of
  compact neighbourhoods of `0` to the box `∏ (u_i • K i)`. Its measure for the product of
  Haar measures is therefore multiplied by `∏ distribHaarChar (C i) (u_i)`.
  `distribHaarChar_prod` is the binary version.

Units of products.

- `map_comap_unitsVal_pi` says that `MulEquiv.piUnits` carries
  `(Measure.pi μ).comap Units.val` to `Measure.pi` of the measures `(μ i).comap Units.val`.
  Here the measures `μ i` are σ-finite, the rings `C i` are second countable with Borel
  σ-algebras (also on the unit groups), and `Units.val` is an open embedding for the product
  and for each factor. Both sides agree on boxes, since `Units.val` maps the preimage of a box
  of unit sets onto the box of their images. `Measure.pi_eq` concludes.
  `map_comap_unitsVal_prod` is the binary version, for σ-finite `μ₁` and `μ₂`, via
  `Measure.prod_eq`.
- `map_unitHaarOfAdditive_pi` is assertion 2 under these hypotheses. The rings `C i` are second
  countable locally compact topological rings with Borel σ-algebras (also on the unit groups),
  each with a `CompactOpenExhaustion (C i)` instance, and their product is locally compact.
  `Units.val` is an open embedding for the product and for each factor, and the measures `μ i`
  are σ-finite. `MulEquiv.piUnits` is a homeomorphism (`ContinuousMulEquiv.piUnits`), so it is
  a measurable equivalence. Transport the density along it, apply `map_comap_unitsVal_pi`, and
  use `pi_withDensity`, with measurable densities by `measurable_inv_distribHaarChar`. The
  density matches by `distribHaarChar_pi`.
- `map_unitHaarOfAdditive_prod` is the binary version. Here `C₁` and `C₂` are second countable
  locally compact topological rings with Borel σ-algebras (also on the unit groups), with
  instances `CompactOpenExhaustion C₁` and `CompactOpenExhaustion C₂`. `Units.val` is an open
  embedding for `C₁ × C₂`, `C₁` and `C₂`, and `μ₁` and `μ₂` are σ-finite. The proof uses
  `Homeomorph.prodUnits` and Mathlib's `prod_withDensity` in place of `pi_withDensity`.

## The statement

`selfDualPi` specialises these results to the algebras of the statement.

- Each algebra `C i` (respectively `C₁`, `C₂`) is a topological ring with its module topology
  (`IsModuleTopology.isTopologicalRing`). It satisfies `IsFiniteDimensionalOverLocalField`,
  which supplies the `CompactOpenExhaustion` instance, local compactness and second
  countability. Local compactness of the product algebra is inferred by instance search.
- The maps `Units.val` are open embeddings by
  `Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal`. This applies to each
  finite-dimensional algebra with the module topology, including the product algebras.
