# The chart level is a compact open subgroup: proof

The module `Langlands.Shimura.Unitary.KottwitzChartLevelCompactOpenProof` proves
`Langlands.Shimura.KottwitzUnramified.ChartLevelCompactOpenStatement` (module
`KottwitzChartLevelCompactOpenStatement`) as the theorem

`Langlands.Shimura.KottwitzUnramified.chartLevelCompactOpen : ChartLevelCompactOpenStatement σ n`,

at the universe parameters `u v w` of `E`, `K` and `A`, for the same `σ` and `n` and under the
same hypotheses as the statement. It uses only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

Throughout, `p` is a finite place of `ℚ`, `ℚ_p = p.adicCompletion ℚ`, `ℤ_p` its valuation ring,
`B = ℚ_p ⊗_ℚ A` with the module topology over `ℚ_p` (the topology from which the module
`Adelic` builds the topology of `LocalPoints σ p`), and `M = ∏_{w ∣ p} M_n(K_w)`
(`MatrixProduct K p n`) with the product topology.

## General lemmas

These are stated without reference to charts, so that they apply equally to the integral levels
over finite extensions of `ℚ_p`.

- `Submonoid.isOpen_units`: if `S` is an open submonoid of a topological
  monoid `α`, then `S.units` (the units `u` with `u` and `u⁻¹` in `S`) is open in `αˣ`. The set
  is the intersection of the preimages of `S` under the continuous maps `u ↦ u` and `u ↦ u⁻¹`.
  The compact counterpart is Mathlib's `Submonoid.units_isCompact`.
- `Langlands.Shimura.ringEquivHomeomorph`: let `𝕜` be a complete nontrivially normed field, `B`
  a finite-dimensional `𝕜`-algebra with its module topology, `M` a Hausdorff topological ring
  and `e : B ≃+* M` a ring isomorphism such that `r ↦ e(r · 1)` is continuous on `𝕜`. Then `e`
  is a homeomorphism. Continuity of `e` is Mathlib's `IsModuleTopology.continuous_of_ringHom`.
  For the inverse, `M` is made a `𝕜`-module through `e ∘ algebraMap 𝕜 B`. Then `e` is
  `𝕜`-linear, so `M` is finite-dimensional. Scalar multiplication on `M` is continuous by the
  hypothesis on scalars. As a Hausdorff topological vector space of finite dimension over a
  complete field, `M` carries its module topology (`isModuleTopologyOfFiniteDimensional`). The
  `𝕜`-linear inverse of `e` is then continuous (`IsModuleTopology.continuous_of_linearMap`).
  `ringEquivHomeomorph_apply` records that the homeomorphism is `e` as a map.
- `Langlands.Shimura.isClosed_similitudes`: for an involution `σ` of an `R`-algebra `A`, where
  `A` is a Hausdorff topological ring and `σ` and `algebraMap R A` are continuous, the similitude
  group `σ.similitudes` is closed in `Aˣ × Rˣ`. By `AlgebraInvolution.mem_similitudes_iff` it is
  the locus where the two continuous maps `(g, μ) ↦ g σ(g)` and `(g, μ) ↦ μ · 1` agree.

## Integral matrices and the chart

- `KottwitzUnramified.isOpen_integralMatrices` and `KottwitzUnramified.isCompact_integralMatrices`:
  the subring `integralMatrices K p n = ∏_{w ∣ p} M_n(O_w)` of `M` is open and compact. It is
  the finite intersection of the preimages of the open valuation rings `O_w`
  (`Valued.isOpen_valuationSubring`) under the continuous coordinate maps. It is also the box
  `∏_w ∏_k ∏_l O_w`, compact by Tychonoff (`isCompact_univ_pi`) and the compactness of each
  `O_w` (`Langlands.Global.isCompact_adicCompletionIntegers`).
- `KottwitzUnramified.continuous_chartEquiv_algebraMap`: `r ↦ chartEquiv φ (r · 1)` is continuous
  on `ℚ_p`. By the Library lemma `KottwitzUnramified.chartEquiv_algebraMap` (module
  `KottwitzPrincipalSeries`), its component at `w` is the scalar matrix of the completion map
  `ℚ_p → K_w`, which is continuous (`FiniteExtension.continuous_completionMap`).
- The proof of `finite_over_rat_of_placeCharts` chooses a place `w` above `p`. The chart at `w`
  identifies `K_w ⊗[K] A` with the finite-dimensional space `M_n(K_w)`. Finiteness descends
  along the faithfully flat extension `K → K_w`, and `Module.Finite.trans` along the tower
  `ℚ → K → A` gives `Module.Finite ℚ A`.
- `KottwitzUnramified.chartHomeomorph` realizes the chart isomorphism
  `chartEquiv φ : B ≃+* M` is a homeomorphism (`chartHomeomorph_apply`: as a map it is
  `chartEquiv φ`). This is `ringEquivHomeomorph` with `𝕜 = ℚ_p`, normed through
  `Valued.toNontriviallyNormedField`, whose topology is the valuation topology of `ℚ_p`. The
  algebra `B` is finite-dimensional over `ℚ_p` by base change from `A`. The target `M` is
  a Hausdorff topological ring. The module topology on `B` is installed by the local instances
  `tensorTopology` and `tensorIsModuleTopology` of this file. It is the same topology
  `moduleTopology ℚ_p B` that the module `Adelic` uses on `Points`.
- `KottwitzUnramified.continuous_pointUnit`: the coordinate map
  `pointUnit φ : LocalPoints σ p →* Mˣ` is continuous. It is the forgetful projection
  `(g, μ) ↦ g`, which is continuous for the subspace topology, followed by the map of units
  induced by the continuous ring map `chartEquiv φ` (`Continuous.units_map`).

## The multiplier on the level

`KottwitzUnramified.multiplier_mem_integers`: let `0 < n`, `c : UnramifiedChart σ p n` and let
`(g, μ)` be a point of `LocalPoints σ p` whose coordinates `x = chartEquiv c.charts g` are
integral. Then `μ ∈ ℤ_p`. The proof follows the Markdown of the statement:

1. The similitude equation `g · τ(g) = μ · 1` holds in `B`, where `τ` is the base change of
   `σ.rationalInvolution` to `ℚ_p`. Applying the chart gives `x · θ(x) = chartEquiv (μ · 1)`.
   Here `θ = transportedInvolution σ c.charts` and `chartEquiv (τ g) = θ(x)` by unfolding `θ`.
2. `θ(x)` is integral. By `c.involution_eq` its `(w, k, l)` entry is
   `c.conj w (x_{w̄} (rev l) (rev k))`, which lies in `O_w` by `c.conj_integer`. Hence the
   product `chartEquiv (μ · 1)` is integral.
3. A place `w` of `K` above `p` exists (the instance `finitePlacesAbove_nonempty`, module
   `LocalDegree`). Since `0 < n` there is the entry `(0, 0)`. By `chartEquiv_algebraMap` and
   `Matrix.algebraMap_matrix_apply`, the `(w, 0, 0)` entry of `chartEquiv (μ · 1)` is the image
   of `μ` under the completion map `ℚ_p → K_w`. This image lies in `O_w`, so `μ ∈ ℤ_p` by
   `FiniteExtension.completionMap_mem_integers_iff` (module `CompletedRamification`).

The level is a subgroup and the multiplier of `g⁻¹` is `μ⁻¹`, so the lemma applied to `g⁻¹`
gives `μ⁻¹ ∈ ℤ_p` as well.

## The main theorem

Let `0 < n`, `p` and `c` be given, and let `O = integralMatrices K p n` as a submonoid of `M`
and `Z = ℤ_p` as a submonoid of `ℚ_p`. By definition, `c.level` is the preimage of `O.units`
under `pointUnit c.charts`.

- *Openness.* `O.units` is open in `Mˣ` by `Submonoid.isOpen_units` and
  `isOpen_integralMatrices`. Its preimage under the continuous map `pointUnit c.charts` is
  open.
- *Compactness.* Let `F : Mˣ → Bˣ` be the map of units induced by the inverse chart, which is
  continuous because `chartHomeomorph` is a homeomorphism. Then
  `c.level = {(g, μ) : g ∈ F(O.units) and μ ∈ Z.units}` as sets of points. For `⊆`, `g` is the
  image under `F` of its coordinates, which lie in `O.units`. The multiplier lies in `Z.units`
  by `multiplier_mem_integers` applied to the point and to its inverse. For `⊇`, if
  `g = F(u)` with `u ∈ O.units`, then the coordinates of `g` are `u`. The set
  `F(O.units) ×ˢ Z.units` is compact: `O.units` and `Z.units` are compact by
  `Submonoid.units_isCompact`, `isCompact_integralMatrices` and the compactness of `ℤ_p`, and
  `F` is continuous. The similitude group is closed in `Bˣ × ℚ_pˣ` by `isClosed_similitudes`.
  Finiteness from the chart makes `B` a topological ring (`IsModuleTopology.isTopologicalRing`).
  It is Hausdorff because it embeds into `M` by `chartHomeomorph`. The involution `τ` is
  continuous as a `ℚ_p`-linear map (`IsModuleTopology.continuous_of_linearMap`), and
  `algebraMap ℚ_p B` is continuous (`continuous_algebraMap`). So the inclusion of
  `LocalPoints σ p` into `Bˣ × ℚ_pˣ` is a closed embedding, and the preimage of a compact set
  under it is compact.

The route is the one described in the Markdown of the statement. Compactness is obtained from
the closed embedding of the similitude group and the compact set of pairs (integral unit
coordinates, unit multiplier). The statement's Markdown instead embeds the level as a closed
subset of `∏_w M_n(O_w) × ∏_w M_n(O_w) × ℤ_p^×`. The two descriptions are equivalent.
