# Fibre classes and the global stable orbital sums

The module `Langlands.Shimura.Unitary.HarrisClozelStableFibreClasses` fixes a unit `δ` of the
division algebra `A` whose twisted norm `a = N(δ)` is regular and unitary. It rewrites the two
fibre weights that the trace comparison of `HarrisClozelGeometricComparison` attaches to `δ` as
finite sums of global orbital integrals:

- the total class weight `divisionFibreTotalWeight` of the norm-one twisted norm fibre of `δ`
  becomes `2^r · c` times the sum of the twisted orbital integrals over the points `Y t` of the
  global fibre of `1 ⊗ a` built from representatives of the local twisted classes at a finite
  set `T` of places (`divisionFibreTotalWeight_eq_sum_twistedOrbitalIntegral`);
- the total contributing Gram-class weight `unitaryContributingTotalWeight` becomes the sum of
  the orbital integrals over the points `Y' t` of `G₀(𝔸_ℚ)` built from representatives of the
  local stable conjugacy classes at `T` (`unitaryContributingTotalWeight_eq_sum_orbitalIntegral`).

Together with the global stable matching `divisionUnitaryStableOrbital_matching` of
`HarrisClozelStableFibreMatching`, this compares the two total weights when the local functions
match stably at the places of `T` (`divisionFibreTotalWeight_eq_unitaryContributingTotalWeight`).
The index sets of the sums are identified with sets of global classes by gluing local
conjugators, using the integral fibre conditions of `HarrisClozelPlaceIntegralFibre` outside `T`.

## Setting

The notation is that of `HarrisClozelStableFibreMatching` and of the modules it cites: `D` is
the central simple unitary datum, `G_d` the division group over `F` with norm-one subgroup
`N_d`, `G_ℚ = divisionRationalGroup D`, `G₀ = D.rationalUnitaryGroupScheme` (assumed connected
reductive, `hG₀`) with norm-one subgroup `N₀`, `θ` the adelic twist of `G_d(𝔸_F)`, `θ_ℚ =
divisionRationalAdelicTwist D` the adelic twist of `G_ℚ(𝔸_ℚ)`, `e = divisionRationalAdelicEquiv
D : G_d(𝔸_F) ≃ G_ℚ(𝔸_ℚ)`, `jA : G₀(𝔸_ℚ) → G_ℚ(𝔸_ℚ)` the map induced by `unitaryDivisionInclusion
D`, `1 ⊗ a = divisionRationalAdelicPoint D a`, and `divisionGoodLevels D i`,
`unitaryGoodLevels D i` the good compact open subgroups at the place `i`. `twistedConj θ g x =
g⁻¹ x θ(g)`; for the identity twist this is conjugation. In addition:

- The norm-one fibre of `δ` consists of the points `x ∈ N_d` whose coordinates have the twisted
  norm of `1 ⊗ δ`. `divisionNormOneFibreClass D δ x hx` (module
  `HarrisClozelNormOneFibreClasses`) is the class of such a point under twisted conjugation by
  `N_d`, `divisionNormOneFibreClassWeight D δ νF φ q` the weight of a class `q`, and
  `divisionFibreTotalWeight D δ νF φ` (module `HarrisClozelGeometricComparison`) the sum of the
  weights of all classes. Here `νF` is a quotient measure compatible with Haar measure on `N_d`
  and a Haar measure `μF` on the common centralizer `C_δ = divisionNormOneFibreCentralizer D δ`
  of the fibre, and `φ` is evaluated through the canonical norm-one test
  `canonicalNormOneTest F G_d hG φ` of a compactly supported `φ` on `G_d(𝔸_F)`.
- `divisionRationalFibreCentralizerMeasure D δ hG x hx μF` (module
  `HarrisClozelDivisionUnitaryCentralizerMeasures`) is the measure on the twisted centralizer of
  `e(x)` built from `μF`, for a norm-one fibre point `x`.
- On the unitary side, `p ∈ Γ₀` is a rational norm-one point with coordinates `a` (`hp`),
  `unitaryPrincipalCentralizerMeasure D hG₀ δ hG hp μF` the image of `μF` on the centralizer of
  `p`, `unitaryGramClass σ δ ha x hx` (module `HarrisClozelUnitaryGramClasses`) the Gram class of
  a unit `x` of `𝔸_E ⊗_E A` with `x⁻¹ (1 ⊗ a) x` unitary, `unitaryGramClassWeight` its weight,
  `contributingGramClasses` the set of Gram classes contributing for a function, and
  `unitaryContributingTotalWeight D hG₀ δ hp μC f` the sum of the weights over the contributing
  Gram classes. `canonicalNormOneAverage ℚ G₀ hG₀ f` is the canonical norm-one average of a
  function `f` on `G₀(𝔸_ℚ)`.
- `ConjugacyRepresentatives θ_v X` is a finite family `rep` of representatives of the twisted
  classes of a local set `X`. `rD v` represents the twisted classes of the local fibre
  `placeTwistedFibre D a v`, and `rU v` the conjugacy classes of the local stable set
  `placeUnitaryStableSet D a v`.
- `IsPlaceIntegralFibre D a q` (module `HarrisClozelPlaceIntegralFibre`) is the conjunction of
  the integral fibre conditions at the finite place `q`: the twisted coset condition at `1 ⊗ a`,
  and the facts that two points of the local fibre (resp. of the local stable set) in the good
  level are twisted conjugate (resp. conjugate) by the good level.
- `IsAdelicFactorization ℚ T fT K f` says that `f` is the restricted tensor product of the local
  functions `fT v` at `v ∈ T` and of the indicators of `K i` outside `T`.
- `r = divisionPositiveCentreRank F A` is the rank of the positive split centre and
  `c = divisionRationalHaarScalar D` the Haar scalar of the restriction of scalars.

## Definitions

- `IsPlaceRepresentativeFamily T rep y₀ Y`: for a number field `K`, a group scheme `G` over `K`,
  a finite set `T` of places, local points `rep v j ∈ G(K_v)` for `v ∈ T` and `j : Fin (n v)`,
  an adelic point `y₀` and a family `Y` of adelic points indexed by `t : ∀ v : T, Fin (n v)`,
  the conjunction of `atPlace v (Y t) = rep v (t v)` for all `t` and `v ∈ T`, and
  `atPlace i (Y t) = atPlace i y₀` for all `t` and `i ∉ T`. The theorems below use it for the
  families `Y` (local representatives `rD v`, components of `e(x₀)` outside `T`), `Y'` (local
  representatives `rU v`, components of `y'` outside `T`) and for the conjugators `gY` (local
  conjugators `gU v`, components of `g` outside `T`).

## Results

### Generic facts

- `transportOrbitSubgroupMeasure_map_eq`: two maps into subgroups `H₁`, `H₂` with the same
  underlying values carry a measure to the same measure on a subgroup `Z` equal to both, after
  transport along the equalities.
- `twistedOrbitalIntegral_eq_of_twistedConj_eq θ`: if `z = g⁻¹ x θ(g)` has the same closed twisted
  centralizer as `x` and `g` commutes with that centralizer, then the twisted orbital integrals of
  any function at `z` and at `x` agree, for quotient measures compatible with the same ambient
  Haar measure and with a Haar measure on the centralizer of `x` and its transport.
- `exists_inv_mul_inv_eq_of_logCoordinates`: in a commutative group isomorphic to a real vector
  space every element is `r⁻¹ r⁻¹`; `exists_positiveCentre_inv_mul_inv_eq` applies this to the
  positive split centre.
- `inverseUnits_inverseUnits_apply`: applying `x ↦ τ(x)⁻¹` twice to a unit gives it back.

### Places of the rational division group

- `divisionRationalLocalTwist_involutive`, `atPlace_twistedConj_divisionRationalAdelicTwist`,
  `twistedConj_mul_divisionRationalLocalTwist`: the local twists are involutions, components of
  twisted conjugates are local twisted conjugates, and twisted conjugation by `g` conjugates the
  twisted norm `z θ_v(z)` by `g`.
- `exists_mem_divisionGoodLevels_twistedConj_eq`: at a finite place `q` with the integral fibre
  conditions for `a`, let `y₀` be a fibre point in the good level, `z` a fibre point and `g` a
  point with `g⁻¹ z θ_q(g)` in the good level. Then `g⁻¹ z θ_q(g) = u⁻¹ y₀ θ_q(u)` for some `u`
  in the good level.
- `exists_twistedConj_eq_of_atPlace_mem` (gluing): let `T` contain the infinite place and the
  finite places where the integral fibre conditions fail, `y₀` a point of the global fibre of
  `1 ⊗ a` in the good levels outside `T`, and `Y` a place representative family for the
  representatives `rD v` and `y₀`. If `z` is on the global fibre and some twisted conjugate of
  `z` lies in the good levels outside `T`, then `z` is a twisted conjugate of some `Y t`.
- `eq_of_twistedConj_eq_conjugacyRepresentatives`: if `Y t` and `Y t'` have components
  `rD v (t v)` and `rD v (t' v)` at every `v ∈ T` and are twisted conjugate, then `t = t'`.

### The division side

- `coord_twistedConj_divisionAdelicInvolution`, `divisionRationalAdelicEquiv_twistedConj`: the
  coordinates and the comparison `e` carry twisted conjugates to twisted conjugates.
- `twistedNorm_coord_of_mul_divisionRationalAdelicTwist`: a point of `G_d(𝔸_F)` whose image `y`
  satisfies `y θ_ℚ(y) = 1 ⊗ a` lies on the twisted norm fibre of `δ`.
- `exists_central_twistedConj_normOne`: every point `w` of `G_d(𝔸_F)` is `g⁻¹ x θ(g)` with `x`
  of norm one and `g` central; `x` and `w` have the same twisted norm coordinates.
- `exists_divisionRationalFibreCentralizerMeasure_eq_map`,
  `transport_divisionRationalFibreCentralizerMeasure_eq`: the division centralizer measure at a
  fibre point `x` built from a measure `m` on `C_δ` is the image of `m` under a map with values
  `c ↦ e(c)`; hence for two fibre points whose images have twisted centralizers equal to one
  subgroup `Z`, the two measures built from the same `m` agree after transport to `Z`.
- `divisionFibreTotalWeight_eq_sum_twistedOrbitalIntegral`: assume the Haar measure on
  `G_ℚ(𝔸_ℚ)` is right invariant, `μF` is a regular right-invariant Haar measure, `νF` is
  compatible with Haar measure on `N_d` and `μF`, and every norm-one fibre point has a closed
  twisted orbit (`hcl`). Let `x₀` be a norm-one fibre point, `T` a finite set of places
  containing the infinite place such that outside `T` the integral fibre conditions hold for `a`
  (`hint`) and the components of `e(x₀)` lie in the good levels (`hx₀K`), and let `φ ∘ e⁻¹`
  factor over `T` through local functions `φT` and the good levels (`hφ`). Let `Y` be a place
  representative family for `rD` and `e(x₀)` with `Y t θ_ℚ(Y t) = 1 ⊗ a`, and `ν t` quotient
  measures compatible with Haar measure on `G_ℚ(𝔸_ℚ)` and the division centralizer measure of
  `x₀` transported to the (equal) twisted centralizer of `Y t`. Then
  `divisionFibreTotalWeight D δ νF (canonicalNormOneTest F G_d hG φ) =
  2^r · c · Σ_t TO_{θ_ℚ}(Y t, ν t, φ ∘ e⁻¹)`.

### The unitary side

- `twistedConj_mem_placeUnitaryStableSet`, `atPlace_twistedConj_id`,
  `atPlace_mem_placeUnitaryStableSet`: the local stable sets are stable under conjugation,
  components of conjugates are conjugates of components, and a point `y'` of `G₀(𝔸_ℚ)` with
  `jA y' = g⁻¹ (1 ⊗ a) g` has its components in the local stable sets.
- `exists_mem_unitaryGoodLevels_twistedConj_eq`: the analogue of
  `exists_mem_divisionGoodLevels_twistedConj_eq` for conjugation in `G₀(ℚ_q)` and the local
  stable set.
- `exists_twistedConj_id_eq_of_atPlace_mem` (gluing): with `T` as above, let `y'` have
  components in the local stable sets and in the good levels outside `T`, and `Y'` a place
  representative family for `rU` and `y'`. If `z` has components in the local stable sets and
  some conjugate of `z` lies in the good levels outside `T`, then `z` is conjugate to some
  `Y' t`.
- `eq_of_twistedConj_id_eq_conjugacyRepresentatives`: if `Y' t` and `Y' t'` have components
  `rU v (t v)` and `rU v (t' v)` at every `v ∈ T` and are conjugate, then `t = t'`.
- `map_adelicFibreCentralizerEquiv_congr`: two adelic centralizer correspondences built from
  equal conjugators carry a measure to the same measure.
- `unitaryAdelicEquiv_eq_conj`: if `jA y' = g⁻¹ (1 ⊗ a) g`, the coordinates of `y'` in
  `𝔸_E ⊗_E A` are `x⁻¹ (1 ⊗ a) x`, where `x` is the unit of `𝔸_E ⊗_E A` given by the coordinates
  of `g`.
- `exists_isCompatible_unitaryAdelicCentralizerMeasure`: a quotient measure on `N₀` compatible
  with Haar measure and the adelic centralizer measure built from `μF` exists.
- `unitaryGramClassWeight_eq_of_conj`: assume the Haar measure on `N₀` is right invariant. Let
  `x₀` be a norm-one fibre point and `z ∈ G₀(𝔸_ℚ)` with `jA z = g⁻¹ (1 ⊗ a) g`, and let `x` be
  the unit given by the coordinates of `g`. For a quotient measure `ν` compatible with Haar
  measure on `G₀(𝔸_ℚ)` and the image of the division centralizer measure of `x₀` under the
  adelic centralizer correspondence at `z`, the weight of the Gram class of `x` for
  `canonicalNormOneAverage ℚ G₀ hG₀ f` is the orbital integral `O(z, ν, f)`.
- `unitaryContributingTotalWeight_eq_sum_orbitalIntegral`: with `x₀`, `T` and `hint` as on the
  division side, let `y'` satisfy `jA y' = g⁻¹ (1 ⊗ a) g` with components in the good levels
  outside `T`, let `f` factor over `T` through local functions `fT` and the good levels, let
  `Y'` be a place representative family for `rU` and `y'` with `jA (Y' t) = (gY t)⁻¹ (1 ⊗ a)
  (gY t)`, and `ν' t` quotient measures compatible with Haar measure on `G₀(𝔸_ℚ)` and the image
  of the division centralizer measure of `x₀` under the adelic centralizer correspondence at
  `Y' t`. Then
  `unitaryContributingTotalWeight D hG₀ δ hp (unitaryPrincipalCentralizerMeasure D hG₀ δ hG hp μF)
  (canonicalNormOneAverage ℚ G₀ hG₀ f) = Σ_t O(Y' t, ν' t, f)`.

### The comparison

- `divisionFibreTotalWeight_eq_unitaryContributingTotalWeight`: assume the hypotheses of the two
  previous theorems, local Haar measures `NE`, `NF` giving the good levels volume one outside a
  finite set `S ⊆ T`, the tail conditions of `divisionUnitaryStableOrbital_matching` for
  `e(x₀)`, `y'` and `g` outside `T` (`htail`), local conjugators `gU v` such that the image of
  `rU v l` in `G_ℚ(ℚ_v)` is `(gU v l)⁻¹ (1 ⊗ a) (gU v l)` at `v ∈ T` (`hgU`), stable matching
  `IsPlaceStableFibreMatching` of `φT v` and `fT v` at every `v ∈ T` (`hloc`), and that `gY` is a
  place representative family for `gU` and `g`. Then
  `c_F · divisionFibreTotalWeight D δ νF (canonicalNormOneTest F G_d hG φ) =
  2^r · c · (c_E · unitaryContributingTotalWeight D hG₀ δ hp
  (unitaryPrincipalCentralizerMeasure D hG₀ δ hG hp μF) (canonicalNormOneAverage ℚ G₀ hG₀ f))`,
  where `c_E = NE.scalar` and `c_F = NF.scalar`.

## Proofs

**Division side.** Every `Y t` lies on the global fibre, so `e⁻¹(Y t)` lies on the twisted norm
fibre of `δ` (`twistedNorm_coord_of_mul_divisionRationalAdelicTwist`) and, by
`exists_central_twistedConj_normOne`, `Y t` is a twisted conjugate `c_t⁻¹ e(x_t) θ_ℚ(c_t)` of
the image of a norm-one fibre point `x_t` by a central `c_t`. The twisted centralizers of all
points of the global fibre coincide (`twistedCentralizer_divisionRationalAdelicTwist_eq`), so
`twistedOrbitalIntegral_eq_of_twistedConj_eq` and
`transport_divisionRationalFibreCentralizerMeasure_eq` give
`TO(Y t, ν t) = TO(e(x_t), ν_t)`. The weight of the class of `x_t` is
`2^r · c · TO(e(x_t), ν_t)` by `divisionNormOneFibreClassWeight_eq_rational`. Distinct `t` give
distinct classes: by `divisionNormOneFibreClass_eq_iff`, equal classes give a twisted
conjugation between `Y t` and `Y t'`, and `eq_of_twistedConj_eq_conjugacyRepresentatives`
applies. Every class `q` of nonzero weight is the class of a fibre point `x`
(`divisionNormOneFibreClassWeight_eq_zero`); its rational twisted orbital integral is nonzero, so
`φ ∘ e⁻¹` is nonzero at some twisted conjugate of `e(x)`
(`exists_ne_zero_of_twistedOrbitalIntegral_ne_zero`), which therefore lies in the good levels
outside `T`. The gluing lemma makes `e(x)` a twisted conjugate of some `Y t`, hence of `e(x_t)`,
and `exists_normOne_twistedConj_eq` turns this into a norm-one twisted conjugation, so `q` is the
class of `x_t`. The support of the weights is thus contained in the image of the finite index
set, on which the classes are distinct; `finsum_eq_sum_of_support_subset` and
`Finset.sum_image` finish.

**Gluing.** At `v ∈ T` the representatives cover the local fibre, giving `t v` and a local
conjugator. Outside `T`, `exists_mem_divisionGoodLevels_twistedConj_eq` gives a conjugator in the
good level (the infinite place lies in `T`). The two families form an adelic family since the
conjugators lie in the good levels outside the finite set `T`
(`isUniformlyIntegral_divisionGoodLevels`), and `glue` gives the global conjugator. The unitary
gluing is the same with `exists_mem_unitaryGoodLevels_twistedConj_eq`. The local lemma uses the
twisted coset condition at `1 ⊗ a` to write the conjugator as a product of a centralizer element
of `1 ⊗ a` and a good-level element, and then the fibre uniqueness in `IsPlaceIntegralFibre`.

**Unitary side.** For `z = Y' t`, `unitaryAdelicEquiv_eq_conj` gives the coordinates
`x⁻¹ (1 ⊗ a) x` with `x` the coordinates of `gY t`. In `unitaryGramClassWeight_eq_of_conj`,
`gY t` is the conjugator `divisionUnitaryConjugator D x` attached to `x`
(`divisionRationalAdelicUnits_rcoord_conjugator`). So the image measure in the hypothesis is the
unitary rational fibre centralizer measure
(`map_adelicFibreCentralizerEquiv_divisionRationalFibreCentralizerMeasure` and
`map_adelicFibreCentralizerEquiv_congr`), and `unitaryGramClassWeight_eq_rational` gives the
weight. Distinct `t` give distinct Gram classes by `unitaryGramClass_eq_iff` and
`eq_of_twistedConj_id_eq_conjugacyRepresentatives`. A Gram class `q` of nonzero weight is the
class of some `x` with `x⁻¹ (1 ⊗ a) x` the coordinates of a norm-one point `x'`; by
`unitaryGramClassWeight_class` and `unitaryAdelicOrbitalIntegral_eq` its orbital integral is
nonzero, so the norm-one average is nonzero at a conjugate `n⁻¹ x' n`. This shows that `q` is
contributing, and, by `canonicalNormOneAverage_unitary`, that `f` is nonzero there, so that the
conjugate lies in the good levels outside `T`. The gluing lemma (with
`map_unitaryNormOneHomeo_eq_conj` for the stable-set condition) and `unitaryGramClass_eq_iff`
identify `q` with the class of some `gY t`. The finite sum over the contributing classes is then
the sum over `t`.

**Comparison.** `divisionUnitaryStableOrbital_matching`, applied with the measure
`divisionRationalFibreCentralizerMeasure D δ hG x₀ hx₀ μF` on the twisted centralizer of `e(x₀)`,
gives `c_F · Σ_t TO(Y t) = c_E · Σ_t O(Y' t)`; substituting the two finite-sum formulas gives the
claim.

The proofs avoid letting the kernel compare measures transported along non-syntactically equal
subgroup equalities: they go through `isCompatible_congr_measure` and the transport lemmas
instead of rewriting inside transported measures. Two right-invariance facts are local
instances: transport along an equality of subgroups and images under adelic centralizer
correspondences keep right invariance.

## Scope

- The families `Y`, `Y'`, `gY`, their fibre and conjugation equations and the quotient measures
  `ν`, `ν'` are hypotheses; the module does not construct global points with prescribed local
  components.
- Local stable matching at the places of `T` (`IsPlaceStableFibreMatching`), the integral fibre
  conditions and the tail conditions outside `T` are hypotheses. No fundamental lemma is used,
  and the constants `c_E`, `c_F`, `2^r` and `c` are not compared.
- The norm `a` is regular and unitary and equals the coordinates of a rational norm-one point
  `p` of `G₀`. The unitary total weight is taken with the measure
  `unitaryPrincipalCentralizerMeasure D hG₀ δ hG hp μF`; the factor `1/2` of the trace comparison
  does not occur here.

## Origin

Clozel (1991, §4.3, (4.13)–(4.14), printed p. 125) rewrites the elliptic part of the twisted
trace as a sum over the regular elliptic elements `γ` of the unitary group modulo stable
conjugacy, and defines the global stable twisted orbital integral at `γ` as the sum of the
twisted orbital integrals over the adelic twisted classes with norm `γ`. He notes that this norm
condition is an equality of local stable classes at every place. Lemma 4.6 (§4.4, printed
pp. 125–126) compares this with the unitary trace (4.4) and deduces
`trace(R(φ) I_θ) = ½ trace r(f)` from association (4.15) at every place. This module makes
explicit, on the fibre of one regular unitary norm `1 ⊗ a`, the step identifying the global
classes with norm `1 ⊗ a` with families of local classes. Outside a finite set `T` the local
class in the good level is unique by the integral fibre conditions, so every global class of
nonzero weight is the class of some `Y t` (resp. `Y' t`), and distinct indices give distinct
classes. The fibre weights of `HarrisClozelGeometricComparison` are thereby sums of global
orbital integrals over families of local stable classes, the form in which Clozel compares
them. The normalizations (norm-one subgroups, the positive centre factor `2^r`, the
restriction-of-scalars scalar `c`, measures transported from one Haar measure `μF` on `C_δ`)
are those of the Library modules cited above; Clozel instead uses Tamagawa measures.
