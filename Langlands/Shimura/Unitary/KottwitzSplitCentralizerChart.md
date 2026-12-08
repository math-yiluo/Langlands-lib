# Centralizers of a split chart as unit groups of centralizer algebras

Let `c : UnramifiedChart σ (rationalPrimePlace p) n` be an unramified chart of a unitary
similitude group `G`, at a prime `p` where every place of `E` above `p` splits in `K`
(`h : IsSplitAbovePrime E K p`). Write `U = UpperMatrices E K n p = Π_{w upper} M_n(K_w)` and
`Ĉ = U × ℚ_p`. The chart splitting `chartSplitting c h` (in `KottwitzSplitChartPoints`)
identifies `G(ℚ_p)` with `Uˣ × ℚ_pˣ`. Its projection is
`π = upperRestrict ∘ chartEquiv : ℚ_p ⊗ A → U`.

The module identifies the centralizer of a point `x ∈ G(ℚ_p)` with the unit group of an
algebra. It then computes Kottwitz's normalization of Haar measures on the centralizer by Cayley
boxes (`CentralizerTangentVolume`, `cayleyBox` in `KottwitzOrbitalCentralizer`) in terms of the
unit Haar measure `unitHaarOfAdditive` of that algebra (in `IdentityDerivativeChartVolume`).
This holds for every point, regular or not.

## The centralizer algebra

- `chartUnitsEquiv c h : G(ℚ_p) ≃* Ĉˣ` is `basePointsEquiv` followed by
  `MulEquiv.prodUnits.symm`. By `chartUnitsEquiv_val`, the value at `g` is
  `(π g, multiplier of g)`.
- `chartCentralizerAlgebra c h x` is `C_x = Subalgebra.centralizer ℚ_p {X̂}`, where `X̂` is the
  value of `chartUnitsEquiv c h x`.
- `chartCentralizerEquiv c h x : Cent(x) ≃* C_xˣ` is the centralizer of `x`
  (`twistedCentralizer (MonoidHom.id _) x`) as the unit group of `C_x`. It is assembled from
  `twistedCentralizer_id`, `centralizerSingletonMulEquiv` (a group isomorphism carries the
  centralizer of an element onto the centralizer of its image) and
  the inverse of `Langlands.CentralSimple.elementCentralizerUnits` (the units of the centralizer subalgebra of a unit `u` are
  the centralizer of `u` in the unit group). By `chartCentralizerEquiv_val` and
  `chartCentralizerEquiv_val'`, the value of `chartCentralizerEquiv c h x g` is that of
  `chartUnitsEquiv c h g`.
- `chartSplitting_projection_algebraMap` and `chartSplitting_projection_smul`: `π` maps scalars
  of `ℚ_p` to scalars and is `ℚ_p`-linear. The proof uses `chartAlgEquiv`.

## Tangent vectors

- `chartTangentMap c h : (ℚ_p ⊗ A) × ℚ_p →ₗ[ℚ_p] Ĉ` sends `(Z, t)` to `(π Z, t)`.
- `chartTangentMap_mem`: a tangent vector of the centralizer of `x`
  (`IsCentralizerTangent (AlgHom.id ℚ ℚ_p) x z`) goes into `C_x`. This uses
  `commute_iff_projection` from `CentralExchangeCayley`.
- `eq_of_chartTangentMap_eq`: tangent vectors of the centralizer with the same image are equal
  (`tangent_eq_of_projection_eq`).
- `exists_chartTangentMap_eq`: every element of `C_x` is the image of a tangent vector of the
  centralizer, namely `tangentOfProjection` of its two components.
- `chartCentralizerVector` and `chartCentralizerBasis c h x b hb`: the images `T (b i)` of a
  tangent basis `b` of the centralizer (`IsCentralizerTangentBasis`) form a basis of `C_x`.
  `chartCentralizerBasis_apply` gives its vectors. By
  `chartCentralizerBasis_equivFun_symm`, the element with coordinates `a` is the image of
  `∑ a i • b i`.

## Cayley points

- `chartUnitsEquiv_of_isCayleyPoint`: if `g` is a Cayley point of `z` (`IsCayleyPoint z g`),
  then the value of `chartUnitsEquiv c h g` is `similitudeCayley (chartTangentMap c h z)`. That
  chart is `(q, t) ↦ ((1 + t/2) · cayleyMap (q - t/2), (1 + t/2)²)`, from
  `ChartDerivativeCalculus`. Apply `projection_cayley_eq` and invert `π (1 - Y)`.
- `commute_ring_inverse`: an element commuting with `b` commutes with `Ring.inverse b`.
- `similitudeCayley_mem`: `similitudeCayley` maps `C_x` into `C_x`.
  `chartCentralizerCayley c h x` is its restriction to `C_x`. `chartCentralizerCayley_val` gives
  its value and `chartCentralizerCayley_zero` shows that it sends `0` to `1`.
- `hasChartDerivative_chartCentralizerCayley`: the restricted chart has identity derivative in
  the coordinates of every basis of `C_x`. It is obtained from
  `hasChartDerivative_similitudeCayley` on `Ĉ` by `HasChartDerivative.of_injective` along the
  inclusion `C_x → Ĉ`.
- `exists_isCayleyPoint_chartCentralizer`: there is `r > 0` such that for every coordinate
  vector `a` with `‖a‖ ≤ r`, the tangent vector `∑ a i • b i` has a Cayley point in the
  centralizer of `x`. Smallness makes `1 ± π Y` and `1 + t/2` units, by
  `exists_isUnit_one_add_linearMap` applied to three linear maps into `Ĉ`.
  `exists_similitude_cayley` then gives a similitude Cayley point. It commutes with `x` because
  its chart value lies in `C_x` and `chartUnitsEquiv` is injective.
- `chartCentralizerEquiv_preimage_eq`: for all sufficiently small `ρ`, the preimage under
  `chartCentralizerEquiv c h x` of the set of values of the restricted chart on the coordinate
  box of radius `ρ` (for `chartCentralizerBasis`) is the set of centralizer elements that are
  Cayley points of `∑ a i • b i` with `‖a‖ ≤ ρ`. One inclusion is
  `chartUnitsEquiv_of_isCayleyPoint`. The other combines the existence of small Cayley points
  with injectivity of `chartCentralizerEquiv`.

## Topology

- `isModuleTopology_chartAlgebra`: `Ĉ` has the `ℚ_p`-module topology. Each completion `K_w`
  has it (`Langlands.BaseChange.isModuleTopology_adicCompletion`), and the property passes to
  matrices, finite products and the factor `ℚ_p`.
- `isModuleTopology_chartCentralizerAlgebra`: so does `C_x`, as a subspace
  (`isModuleTopology_submodule`, in `CenterDecomposition`). The instances
  `chartCentralizerAlgebra_isTopologicalRing` and `chartCentralizerAlgebra_locallyCompactSpace`
  record that `C_x` is a locally compact topological ring.
- `continuous_chartUnitsEquiv_val` and `continuous_chartCentralizerEquiv`: the chart value of
  a point, and `chartCentralizerEquiv`, are continuous (`continuous_chartEquiv`, for the module
  topology on `ℚ_p ⊗ A` used by the topology of the points).
- `isClosed_twistedCentralizer_id`: the centralizer of `x` is closed.

## Haar measures

`exists_map_chartCentralizerEquiv_eq_smul`: let `b` be a tangent basis of the centralizer of
`x` and `μ` an additive Haar measure on `C_x`. There is `m₀` such that for every `m ≥ m₀` and
every Haar measure `mH` on the centralizer,

`mH.map (chartCentralizerEquiv c h x) = (mH (cayleyBox (MonoidHom.id _) x b m) / μ X_m) • unitHaarOfAdditive C_x μ`,

where `X_m` is the set of `v ∈ C_x` whose coordinates in `chartCentralizerBasis c h x b hb`
have sup norm at most `‖p‖^m`.

Proof. The centralizer is closed in the second countable locally compact group `G(ℚ_p)`, hence
σ-compact. `C_xˣ` is locally compact and Hausdorff, being open in the finite-dimensional
`C_x`. So the continuous group isomorphism `chartCentralizerEquiv` is a homeomorphism
(`continuousMulEquivOfContinuous`). `exists_map_eq_smul_unitHaarOfAdditive` (in
`ChartDerivativeCalculus`), applied to the restricted chart, gives the formula with the
preimage of a chart image at every small radius `ρ`. Take `ρ = ‖p‖^m` for large `m`.
`chartCentralizerEquiv_preimage_eq` and `cayleyBox_eq_chartImage` (in
`KottwitzCayleyBoxVolume`) identify that preimage with `cayleyBox … m`.

## Origin

At a split place the similitude group is `GL(U) × GL_1` and the centralizer of a semisimple
element is the unit group of its centralizer algebra. The module makes this precise for
Kottwitz's normalization of centralizer measures by a tangent volume. It is the ordinary-side
input to comparing those measures with trace-form unit measures for the singular orbital
identity at the split unramified charts (Arthur–Clozel, *Simple Algebras, Base Change, and the
Advanced Theory of the Trace Formula* (1989), Chapter 1).
