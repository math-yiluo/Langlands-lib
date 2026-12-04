# Product coordinates on the groups of a split chart

Let `E` be a totally real field, `K` a CM quadratic extension, `σ` an involution of the second
kind on a `K`-algebra `A` that is finite-dimensional over `ℚ`, and `c` an unramified chart of the
unitary similitude group `G` of `(A, σ)` above a prime `p`. Assume that every place of `E` above
`p` splits in `K` (`IsSplitAbovePrime E K p`). Each place `v` of `E` above `p` then has two places
of `K` above it, and the module `KottwitzSplitChartPoints` calls one of them upper
(`IsUpperPlace`); the other is its conjugate. Write `UpperPlace E K p` for the type of upper
places.

The modules `KottwitzSplitChartPoints` and `KottwitzSplitChartExtension` identify, as groups,

- `G(ℚ_p)` with `Π_{w upper} GL_n(K_w) × ℚ_p^×` (`basePointsEquiv`), and
- for a test datum `D` with unramified extension `L` of `ℚ_p`, the group `G(L)` with
  `Π_{w upper} GL_n(K_w ⊗[ℚ_p] L) × L^×` (`extensionPointsEquiv`).

This module makes both identifications isomorphisms of topological groups. On the target
it uses the topologies that the Library's spherical Hecke algebras and the fundamental lemma
use. It records how the second one transforms the Frobenius twist and the ordered norm. It
also describes the integral levels at a split prime by integrality at the upper places and
integrality of the multiplier.

## General topology

- `isModuleTopology_of_isScalarTower`: a finite module over a topological field `S`, with the
  `S`-module topology, has the `R`-module topology when `S` has the `R`-module topology.
- `locallyCompact_t2_of_isModuleTopology`, `secondCountable_of_isModuleTopology`: a finite
  module with the module topology over a locally compact Hausdorff (respectively second
  countable) topological field is locally compact and Hausdorff (respectively second
  countable). Both use a basis, which gives a linear homeomorphism with `S^d`.
- `continuousMulEquivOfContinuous`: a continuous group isomorphism from a σ-compact
  topological group onto a locally compact Hausdorff topological group is an isomorphism of
  topological groups. This is the open mapping theorem `MonoidHom.isOpenMap_of_sigmaCompact`.
- `matrixOneRingEquiv R : R ≃+* Matrix (Fin 1) (Fin 1) R`, with continuity in both
  directions, and `continuous_units_mapEquiv`: a continuous ring isomorphism gives a
  continuous isomorphism of unit groups.

## The completions as `p`-adic fields

`splitPlaceField w` (from `KottwitzSplitChartFactorConcordance`) is the completion `K_w` of
`K` at a place `w` above `p`, as a finite extension of `ℚ_p`.

- `splitPlaceField_topology_eq`: the canonical topology of `splitPlaceField w` is the
  completion topology of `K_w`. The completion topology makes `K_w` a Hausdorff topological
  ring with continuous `ℚ_p`-action (`continuous_splitPlaceField_algebraMap`). By
  `isModuleTopologyOfFiniteDimensional` it is the `ℚ_p`-module topology, which is the
  canonical topology by `PadicField.canonicalTopologicalData_topology`.
- `continuous_toSplitPlaceField`: the identity from `K_w` to `splitPlaceField w` is
  continuous.
- `mem_splitPlaceField_integers_iff`: given `e : K_w → ℚ̄_p` over the chart's base field such
  that `e x` is integral exactly when `x` is, the integers of `splitPlaceField w` for its
  canonical data are the integers of `K_w`. The canonical norm is computed by any embedding
  into `ℚ̄_p` (`norm_padicAlgHom_eq`).
- `splitPlaceGeneralLinear_topology_eq`, `rationalGeneralLinear_topology_eq`: the canonical
  topologies of `GL_m(K_w)` and `GL_m(ℚ_p)` are the usual ones.

## The group `G(ℚ_p)`

- `continuous_chartEquiv`: the matrix charts `ℚ_p ⊗[ℚ] A ≃ Π_w M_n(K_w)` are continuous for
  the module topology of the source. They are ring homomorphisms whose restriction to
  `ℚ_p` is continuous (`IsModuleTopology.continuous_of_ringHom`).
- `baseMatrixOneEquiv`: the chart's base field `BaseField p ≅ ℚ_p` as the `1 × 1` matrices
  over `ℚ_p`.
- `baseCoordinatesMulEquiv c hsplit : G(ℚ_p) ≃* Π_{w upper} GL_n(splitPlaceField w) ×
  GL_1(ℚ_p)`. It is `basePointsEquiv` followed by `MulEquiv.piUnits` and
  `baseMatrixOneEquiv` on the multiplier. `baseCoordinatesMulEquiv_fst_val` and
  `baseCoordinatesMulEquiv_snd_val` give its components: the chart at `w` of the point, and
  the multiplier.
- `continuous_baseCoordinatesMulEquiv`: it is continuous, by `continuous_chartEquiv` and the
  previous section.
- `baseCoordinates c hsplit`: the same map as an isomorphism of topological groups, for the
  canonical topologies of the factors. `G(ℚ_p)` is σ-compact (locally compact and second
  countable) and the target is locally compact and Hausdorff, so the open mapping theorem
  applies.

## The group `G(L)` of a test datum

Here `L` is the field of `D.extension` with the topology of its local data, and `K_w ⊗[ℚ_p] L`
carries the module topology over `splitPlaceField w` (`factorTopology`).

- `continuous_factorIncludeRight`: `l ↦ 1 ⊗ l` from `L` to `K_w ⊗[ℚ_p] L` is continuous. It
  is a ring homomorphism whose restriction to `ℚ_p` is the continuous map
  `ℚ_p → K_w → K_w ⊗ L`.
- `continuous_extensionChart_apply`: the chart over `L` at each place is continuous for the
  `L`-module topology of `L ⊗[ℚ] A`.
- `extensionCoordinatesMulEquiv D hsplit : G(L) ≃* Π_{w upper} GL_n(K_w ⊗[ℚ_p] L) × GL_1(L)`.
  It is `extensionPointsEquiv` followed by `MulEquiv.piUnits` and `matrixOneRingEquiv`. Its
  components are `upperFactor D hsplit w` and `D.multiplierFactor` (`KottwitzSplitChartNormFibre`;
  `extensionCoordinatesMulEquiv_fst`, `extensionCoordinatesMulEquiv_snd`).
- `factor_locallyCompact_t2`: `K_w ⊗[ℚ_p] L` is locally compact and Hausdorff.
- `extensionCoordinates D hsplit`: the same map as an isomorphism of topological groups. The
  group `G(L)` is locally compact and second countable, since `L` is second countable as a
  finite-dimensional `ℚ_p`-space. Each `GL_n(K_w ⊗ L)` is locally compact and Hausdorff
  through the closed embedding `Units.embedProduct`.
- `extensionCoordinates_twist`: the Frobenius twist of `D` acts on the coordinates by the
  Frobenius `1 ⊗ φ` on the entries of each factor (`factorFrobenius`) and by `φ` on the
  multiplier (`upperFactor_twist`, `multiplierFactor_twist`).
- `extensionCoordinates_norm`: the ordered norm `N(δ) = δ · φ(δ) ⋯ φ^{d-1}(δ)`, with
  `d = [L : ℚ_p] = localDegree p θ nfun * j`, acts on the coordinates by the cyclic norm of each
  factor (`cyclicNorm`). This follows from the twist formula, since the coordinates are a
  group homomorphism (`TestDatum.map_norm_of_twist`).

## Integral levels at a split prime

Fix a geometric chart `C` over `c` and `θ`, so that `C.coordinates` identifies `ℚ̄_p ⊗[ℚ] A`
with `Π_{i : K → ℂ} M_n(ℚ̄_p)` and each label `i` lies over the place `harrisPlace p θ i` of `K`
above `p`. For a field `S` with `e : S →ₐ[ℚ] ℚ̄_p`, `pointMatrices C e g i` is the
`i`-component of a point `g ∈ G(S)` and `integralLevel C e` the subgroup of points `g` with
`g` and `g⁻¹` integral in all coordinates (`KottwitzLocalTestDatum`).

- `point_eq_multiplier_mul_involution`: every point satisfies `g = ν(g) · σ(g⁻¹)`, where
  `ν(g)` is the multiplier. This is the similitude identity `g⁻¹ σ(g⁻¹) = ν(g)⁻¹` rearranged.
- `pointMatrices_eq_multiplier_mul`: if `n > 0`, the `(a, b)` coordinate of `g` at `i` is
  `e(ν(g))` times the `(b̄, ā)` coordinate of `g⁻¹` at the conjugate label `ī`, where
  `ā = n - 1 - a` (`Fin.rev`). This combines the previous identity with
  `GeometricChart.coordinatesOver_involution`, the involution in geometric coordinates.
- `multiplier_mem_of_mem_integralLevel`: for `g` in the integral level, `e(ν(g))` is
  integral. The product `g σ(g)` is the scalar `ν(g)`, and both factors are integral.
- `mem_integralLevel_iff_upper`: if `n > 0` and every place of `E` above `p` splits in `K`, a
  point `g` lies in `integralLevel C e` if and only if the coordinates of `g` and `g⁻¹` at the
  labels `i` over upper places are integral, and `e(ν(g))` and `e(ν(g⁻¹))` are integral. For a
  label over a place that is not upper, the conjugate label lies over an upper place
  (`harrisPlace_conjugate`, `isUpperPlace_placeConj_iff`), and the previous identity
  expresses the coordinates there.
- `mem_level_iff_upper`: under the same hypotheses, a point `g ∈ G(ℚ_p)` lies in the
  hyperspecial level `c.level` if and only if the charts of `g` and `g⁻¹` at every upper place
  `w` have entries in the integers of `K_w`, and the images in `ℚ̄_p` of the multipliers of
  `g` and `g⁻¹` are integral. Over the base field the geometric coordinates at a label are the
  chart at its place, mapped by the place embedding (`GeometricChart.extendsChart`). The
  place embeddings detect integrality (`GeometricChart.integers`), and the integral level for
  `baseEmbedding p` is `c.level` (`integralLevel_base`).

## Sources

The module follows no specific published proof. The algebraic decompositions are the
Library's `basePointsEquiv` and `extensionPointsEquiv`, and this module adds the topology. The
descriptions of the levels follow from the definitions of the Library's `integralLevel` and
`UnramifiedChart.level`.
