# Matching of orbital integrals on a regular twisted norm fibre over ℚ

The module `Langlands.Shimura.Unitary.HarrisClozelDivisionUnitaryMatching` compares the global
twisted orbital integral at a point `y` of the Harris division group `G_ℚ(𝔸_ℚ)` with the global
orbital integral at a point `y'` of the rational unitary group `G₀(𝔸_ℚ)`. Here the twisted norm
of `y` is the point `1 ⊗ a` of a regular unitary unit `a`, and the image of `y'` is conjugate
to `1 ⊗ a`. Suppose the test functions are restricted tensor products over a finite set `T` of
places, with matching local orbital integrals at the places of `T`. Then the two integrals agree
up to two kinds of factors: the ratios of ambient to product Haar measures, and the scale `s`
relating the two global centralizer measures that define the quotient measures.

## Setting

`D : CentralSimpleUnitaryData E F A n` is a central simple unitary datum ([`CMData`](CMData.md))
with `A` a central division algebra over `F`. `G_ℚ = divisionRationalGroup D` has the adelic
twist `θ = divisionRationalAdelicTwist D` and the local twists
`θ_v = divisionRationalLocalTwist D v`. `G₀ = D.rationalUnitaryGroupScheme`, and `j` is the map
`G₀(𝔸_ℚ) → G_ℚ(𝔸_ℚ)` induced by `unitaryDivisionInclusion D`. The good levels are
`divisionGoodLevels D v` and `unitaryGoodLevels D v`
([`HarrisClozelUnitaryGoodLevels`](HarrisClozelUnitaryGoodLevels.md)). `a ∈ Aˣ` is unitary and
regular (`JacquetLanglands.IsRegular F A a`). `y ∈ G_ℚ(𝔸_ℚ)` satisfies `y θ(y) = 1 ⊗ a`, and
`y' ∈ G₀(𝔸_ℚ)` and `g ∈ G_ℚ(𝔸_ℚ)` satisfy `j(y') = g⁻¹ (1 ⊗ a) g`. The adelic and local
centralizer correspondences `adelicFibreCentralizerEquiv` and `placeFibreCentralizerEquiv` are
those of [`HarrisClozelAdelicFibreCentralizers`](HarrisClozelAdelicFibreCentralizers.md) and
[`HarrisClozelPlaceFibreCentralizers`](HarrisClozelPlaceFibreCentralizers.md).

`NE : AdelicHaarFactors ℚ G_ℚ (divisionGoodLevels D) S` and
`NF : AdelicHaarFactors ℚ G₀ (unitaryGoodLevels D) S` are families of local Haar measures that
give the good levels volume one outside a finite set `S`. `NE.scalar` and `NF.scalar` are the
ratios of ambient Haar measure to the corresponding product measures
([`AdelicHaarNormalization`](../../TraceFormula/AdelicHaarNormalization.md)).
`IsAdelicFactorization ℚ T φT U φ` says that `φ` is the restricted tensor product of the local
functions `φT i` at `i ∈ T` and of the indicators of `U i` at `i ∉ T`.

## Definition

`IsPlaceFibreMatching D ha hreg v hy hy' mG mG' φ f`: at the place `v`, with `hy : y θ_v(y) =
1 ⊗ a` and `hy' : j_v(y') = g⁻¹ (1 ⊗ a) g`, take a Haar measure `mC` on the twisted centralizer
of `y`, its image under `placeFibreCentralizerEquiv` on the centralizer of `y'`, and quotient
measures `ν₁`, `ν₂` compatible with `(mG, mC)` and with `(mG', image of mC)`. For every such
choice, the twisted orbital integral of `φ` at `y` for `ν₁` equals the orbital integral of `f` at
`y'` for `ν₂`. Here `mC` is assumed right invariant as well as Haar.

## Results

Generic, for a group scheme `G` over a number field `K` whose underlying scheme is affine, a
placewise twist `Θ` with local twists `θ_i`, a point `δ` and the splitting
`G(𝔸_K) ≃ Π_{k} G(K_{d k}) × G(𝔸_K)^T`:

- `awayCentralizer_mul_comm`: if the twisted centralizer of `δ` is commutative, so is the twisted
  centralizer in `G(𝔸_K)^T` of the component of `δ` away from `T`.
- `mem_splitCentralizerBox_iff_atPlace`: an element lies in the box cut out by sets `B k` at the
  places of `T` and by the subgroup of `G(𝔸_K)^T` with components in `U i` outside `T` if and
  only if its component at each `d k` lies in `B k` and its component at each `i ∉ T` lies in
  `U i`.
- `measurableSet_splitCentralizerBox_of_openSubgroup`: if the structure morphism of `G` is
  locally of finite type, such a box is measurable when the `B k` are measurable and the
  subgroup away from `T` is open.

Local:

- `localTwistedCentralizer_mul_comm`: the twisted centralizer at `v` of a point with local
  twisted norm `1 ⊗ a` is commutative.
- `localUnitaryCentralizer_mul_comm`: the centralizer of `y'_v` in `G₀(ℚ_v)` is commutative.

Global:

- `divisionUnitaryOrbital_matching NE NF ha hreg hy hy' T hST htail φT fT hloc φ hφ f hf M M' s
  hM ν hν ν' hν'`. Let `S ⊆ T`, and suppose that for every `i ∉ T`:
  - `y_i`, `y'_i` and `g_i` lie in the good levels;
  - `y_i` satisfies the twisted coset condition for the good level of `G_ℚ(ℚ_i)`;
  - `y'_i` satisfies the coset condition for the good level of `G₀(ℚ_i)`.

  Suppose `φ` and `f` are restricted tensor products over `T` of `φT` and `fT`, and
  `IsPlaceFibreMatching` holds at every `i ∈ T` for `NE.localMeasure i`, `NF.localMeasure i`,
  `φT i` and `fT i`. Let `M` and `M'` be right-invariant measures on the twisted centralizer of
  `y` and the centralizer of `y'`, finite on compacts and positive on open sets. Assume the image
  of `M` under `adelicFibreCentralizerEquiv` is `s M'`. Then for quotient measures `ν`, `ν'`
  compatible with `(Haar, M)` and `(Haar, M')`:
  `(s · NF.scalar) · TO_θ(y, ν, φ) = NE.scalar · O(y', ν', f)`.

  The ambient Haar measures of `G_ℚ(𝔸_ℚ)` and `G₀(𝔸_ℚ)` are assumed right invariant.

## Proofs

The three generic results restate, for an arbitrary affine group scheme (locally of finite type
for the measurability statement), auxiliary steps of the proof of `fullOrbitalIntegral_matching`
([`GeneralLinearBaseChangeFullMatching`](../../TraceFormula/GeneralLinearBaseChangeFullMatching.md)).
The away part embeds into the full twisted centralizer through
`twistedCentralizerProductEquiv`. Box membership follows from
`atPlace_finiteSetDecompositionFin_symm_snd_of_not_mem`. Measurability holds because the box is
an intersection of preimages under continuous maps.

The local twisted centralizer is `{c : θ_v c = c, c commutes with 1 ⊗ a}`
(`mem_twistedCentralizer_divisionRationalLocalTwist_iff`). Elements commuting with `1 ⊗ a`
commute with each other (`commute_of_commute_divisionRationalLocalPoint`). The unitary
centralizer is commutative because `placeFibreCentralizerEquiv` is a group isomorphism.

`divisionUnitaryOrbital_matching` is `splitOrbital_matching` applied to the splittings at `T` of
`G_ℚ(𝔸_ℚ)` and `G₀(𝔸_ℚ)`, with the following choices:

- the local measures are `NE.localMeasure` and `NF.localMeasure`;
- the local centralizer measures at the places of `T` are a Haar measure and its image under
  `placeFibreCentralizerEquiv`, both right invariant by commutativity;
- the tail subgroups are the good units away from `T`, and the tail measures are the normalized
  ones of `NE` and `NF`, each of volume one on its subgroup;
- the ambient comparisons are `NE.ambient_eq_smul` and `NF.ambient_eq_smul`.

The tails satisfy the coset conditions by `isTwistedCosetCondition_awayUnit`. The away twist
preserves the good units by `divisionRationalLocalTwist_mem_divisionGoodLevels`. The global and
away centralizers are commutative by `centralizerAtPlace_mul_comm` and
`awayCentralizer_mul_comm`, so their Haar measures are right invariant.

Take compact identity neighbourhoods `B k` in the local twisted centralizers, and let `B' k` be
their images. The preimage under `adelicFibreCentralizerEquiv` of the unitary box is the twisted
box, for two reasons:

- at the places of `T`, by `atPlace_adelicFibreCentralizerEquiv`;
- outside `T`, by `placeFibreCentralizerEquiv_mem_unitaryGoodLevels_iff`, because `g_i` lies in
  the good level.

Hence `M(box) = s M'(box')`. The test functions are written as split products by
`splitProductFunction_eq_of_factorization`.

On the part away from `T`, the test function is the indicator of the good units `U`. By the coset
condition, `splitOrbital_matching` evaluates this factor as `μ(U) / m_C(C ∩ U)`
(`twistedOrbitalIntegral_unit_of_coset`), where `μ` is the tail measure and `m_C` a Haar measure
on the away centralizer `C`. The numerators are one, because the tail measures of `NE` and `NF`
give `U` volume one. The denominators `m_C(C ∩ U)` on the two sides are accounted for by the
comparison `M(box) = s M'(box')` of the centralizer boxes.

## Scope

- The finite set `T` and all conditions outside it are hypotheses. So are the local matchings
  at the places of `T`, the right invariance of the ambient Haar measures, and the existence of
  `y'` and `g`.
- The local matching at a place of `T` is an equality of individual orbital integrals for the
  one pair `y`, `y'`. It is not a comparison of stable sums over several classes.
- The theorem does not show that local matching holds at any place, nor does it supply
  compatible quotient measures.

## Origin

In the comparison of the twisted trace formula of the quadratic base change with the trace
formula of the unitary group (Clozel 1991, (4.11) and (4.14)–(4.15), printed pp. 124–125), the
global orbital integrals are factored over places, and the local conditions compare stable sums
of orbital integrals. This module proves a conditional comparison for one norm pair `y`, `y'`,
derived from the Library's `splitOrbital_matching` and following the structure of
`fullOrbitalIntegral_matching`. Away from a finite set `T`, the data are unramified, and the
factor of each orbital integral there is the mass of the good level divided by the mass of its
intersection with the centralizer. At the places of `T`, equality of the individual local
orbital integrals is a hypothesis.
