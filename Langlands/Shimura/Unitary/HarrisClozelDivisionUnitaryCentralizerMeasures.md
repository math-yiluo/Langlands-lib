# Matched centralizer measures on a regular twisted norm fibre

The module `Langlands.Shimura.Unitary.HarrisClozelDivisionUnitaryCentralizerMeasures` takes one
measure `m` on the common twisted centralizer `C_δ` of a regular twisted norm fibre of the Harris
division group. It builds two measures from `m`: one on the twisted centralizer of a point
`y ∈ G_ℚ(𝔸_ℚ)` of the fibre, and one on the centralizer of a matching point `y' ∈ G₀(𝔸_ℚ)`.
It proves that the Library's centralizer correspondence `adelicFibreCentralizerEquiv` carries the
first measure exactly onto the second, so the scale `s` in the hypothesis `hM` of
`divisionUnitaryOrbital_matching` (module `HarrisClozelDivisionUnitaryMatching`) is `1` for these
measures.

## Setting

- `D : CentralSimpleUnitaryData E F A n` is a CM datum: `E` is totally real, `F/E` is a totally
  complex quadratic extension, and `A` is a central division algebra over `F` (a `DivisionRing`,
  finite-dimensional and central over `F`) with compatible `ℚ`-algebra structures. `hG₀` says that
  `G₀ = D.rationalUnitaryGroupScheme` is connected reductive.
- `G_d = divisionGroup` is the unit group of `A` over `F`, with adelic points `G_d(𝔸_F)`, twist
  `θ = divisionAdelicInvolution D` and norm-one subgroup `N_d = normOneSubgroup F G_d` with the
  twist `θ_N = divisionNormOneInvolution D`.
- `G_ℚ = divisionRationalGroup D` is the unit group of `A` over `ℚ`, with twist
  `θ_ℚ = divisionRationalAdelicTwist D` on `G_ℚ(𝔸_ℚ)`, and
  `e = divisionRationalAdelicEquiv D : G_d(𝔸_F) ≃ G_ℚ(𝔸_ℚ)`.
- `N₀ = normOneSubgroup ℚ G₀`, and `unitaryNormOneHomeo D _ hG₀ : N₀ ≃ G₀(𝔸_ℚ)` is the inclusion
  (module `HarrisClozelUnitaryNormOneFull`). `ι₀ = unitaryNormOneEquiv D _ hG₀` identifies `N₀`
  with the unitary units of `𝔸_E ⊗_E A`, and `j : G₀(𝔸_ℚ) → G_ℚ(𝔸_ℚ)` is induced by
  `unitaryDivisionInclusion D`.
- `δ ∈ Aˣ`, `a = D.involution.twistedNorm δ` (the Library's `δ · σ.inverseUnits δ` for the
  involution `σ` of `D`), and `1 ⊗ a` its image in `(𝔸_E ⊗_E A)ˣ`. The instance `Fact (IsRegular F A a)` says that `a` is
  regular. `C_δ = divisionNormOneFibreCentralizer D δ` is the Library's common twisted
  centralizer in `N_d` of the points on the fibre of `δ`.
- For a point `x`, `C_x` is the twisted centralizer `{c | c⁻¹ x θ(c) = x}` for the relevant twist.

## Definitions

- `divisionUnitaryConjugator D x : G_ℚ(𝔸_ℚ)`, for `x ∈ (𝔸_E ⊗_E A)ˣ`, is the point whose
  coordinates in `𝔸_E ⊗_E A` are `x`, namely `e` applied to the point of `G_d(𝔸_F)` with
  coordinates `x`.
- `divisionRationalFibreCentralizerMeasure D δ hG x hx m`, for `x ∈ N_d` whose twisted norm in
  `𝔸_E ⊗_E A` equals that of `1 ⊗ δ` (`hx`), is a measure on `C_{e x} ⊂ G_ℚ(𝔸_ℚ)`. It is the
  image of `m` under three maps: the identification `C_δ = C_x ⊂ N_d` given by the Library's
  `divisionNormOne_twistedCentralizer_eq_fibreCentralizer` (as `transportOrbitSubgroupMeasure`),
  the isomorphism `divisionNormOneCentralizerEquiv` of `C_x ⊂ N_d` with `C_x ⊂ G_d(𝔸_F)`, and the
  restriction `twistedCentralizerEquiv e θ θ_ℚ _ x` of `e`.
- `unitaryRationalFibreCentralizerMeasure D hG₀ δ hG hp xu hx' m`, for a principal point
  `p ∈ Γ₀` with coordinates `a` (`hp`) and `x' ∈ N₀` with `ι₀ x' = xu⁻¹ (1 ⊗ a) xu` (`hx'`), is
  a measure on the centralizer of `x'` in `G₀(𝔸_ℚ)`. It is the image of `m` under the Library's
  `divisionUnitaryCentralizerEquiv` (onto the centralizer of `p` in `N₀`), then the Library's
  `unitaryAdelicCentralizerMeasure` (the image under `unitaryCentralizerAdelicConj`, onto the
  centralizer of `x'` in `N₀`), then the restriction of `unitaryNormOneHomeo`.

## Results

- `transportOrbitSubgroupMeasure_eq_map h m`: for equal subgroups `H' = H`, the Library's
  `transportOrbitSubgroupMeasure h m` is the image of `m` under the map `H → H'` that keeps each
  element.
- `divisionRationalAdelicUnits_rcoord_map u`: for `u ∈ G₀(𝔸_ℚ)`, the coordinates of `j u` in
  `𝔸_E ⊗_E A` are the unitary coordinates `unitaryAdelicEquiv D u`.
- `divisionRationalAdelicUnits_rcoord_conjugator x`: the coordinates of
  `divisionUnitaryConjugator D x` are `x`.
- `divisionRationalAdelicUnits_rcoord_adelicPoint a`: the coordinates of
  `divisionRationalAdelicPoint D a` are `1 ⊗ a`.
- `divisionRationalAdelicEquiv_mul_twist_of_fibre D δ x hx`: for `x ∈ G_d(𝔸_F)` with the twisted
  norm condition `hx`, `e x · θ_ℚ(e x) = divisionRationalAdelicPoint D a`.
- `map_unitaryNormOneHomeo_eq_conj D hG₀ δ xu x' hx'`: under `hx'`,
  `j (x') = g⁻¹ · divisionRationalAdelicPoint D a · g` with `g = divisionUnitaryConjugator D xu`.

These two results are the hypotheses `hy` and `hy'` of `adelicFibreCentralizerEquiv` for the
pair `y = e x`, `y' = x'` and the conjugator `g`.

- `map_adelicFibreCentralizerEquiv_divisionRationalFibreCentralizerMeasure D hG₀ δ hG hp x hx xu
  hx' m` (main result): the image of `divisionRationalFibreCentralizerMeasure D δ hG x hx m` under
  `adelicFibreCentralizerEquiv` (for `y = e x`, `y' = x'`, `g = divisionUnitaryConjugator D xu`)
  is `unitaryRationalFibreCentralizerMeasure D hG₀ δ hG hp xu hx' m`.

The main result holds for every measure `m` on `C_δ`, with no invariance or finiteness
hypothesis on `m`.

## Proofs

- `transportOrbitSubgroupMeasure_eq_map`: after substituting the equality, the map is the
  identity.
- The coordinate results follow from the Library's coordinate identities
  `rcoord_map_unitaryDivisionInclusion`, `divisionRationalAdelicUnits_rcoord`,
  `rcoord_divisionRationalAdelicPoint`, `rcoord_divisionRationalAdelicTwist` and
  `twistedNorm_baseChange`, together with injectivity of the coordinate maps.
- Main result. Both measures are images of `m` under a composite of continuous maps, and
  `Measure.map_map` turns each side into the image of `m` under one composite. The two composites
  agree pointwise: for `z ∈ C_δ`, both send `z` to the point of `G₀(𝔸_ℚ)` with unitary
  coordinates `xu⁻¹ · coord(z) · xu`, where `coord(z)` is the coordinate of `z` in
  `𝔸_E ⊗_E A`. On the division side this uses `adelicFibreCentralizerEquiv_apply` (conjugation by
  `g`) and the coordinate results above. On the unitary side it uses the Library's
  `unitaryNormOneEquiv_unitaryCentralizerAdelicConj` and
  `unitaryNormOneEquiv_divisionUnitaryCentralizerEquiv`.

## Scope

- The module compares the centralizer measures of one norm pair. It says nothing about the
  quotient measures or the ambient Haar measures, which enter the matching theorem separately.
- Neither measure is shown here to be a Haar measure or right invariant; these properties,
  which the matching theorem requires of its centralizer measures, are not proved in this
  module.

## Origin

In the comparison of the twisted trace formula of quadratic base change with the trace formula
of the unitary group (Clozel 1991, §4.3, (4.10)–(4.11), printed p. 124, and (4.14), printed
p. 125; §4.4, (4.15), printed p. 125), the twisted orbital integral at a point `η` of norm `γ`
and the orbital integral at the unitary point `γ` are taken with compatible measures on the two
centralizers, which are inner forms of each other. For the Harris division datum the Library's
`divisionUnitaryCentralizerEquiv` identifies them. This module derives such compatible measures
for the Library's adelic models of the two groups: both centralizer measures are transported
from one measure on `C_δ`, and the Library's centralizer correspondence matches them exactly. It
adds no mathematical input beyond the Library's coordinate identities.
