# Twisted centralizers of a split chart as unit groups of twisted centralizer algebras

This module is the Frobenius-twisted counterpart of `KottwitzSplitCentralizerChart`. Let
`c : UnramifiedChart σ (rationalPrimePlace p) n` be an unramified chart, `D : TestDatum c θ nfun j`
a test datum with unramified extension `L = D.extension.field.Carrier` of `ℚ_p` and arithmetic
Frobenius `φ`, and `h : IsSplitAbovePrime E K p`. Write `Q_L = UpperExtensionMatrices E K n p L`,
which is `Π_{w upper} M_n(K_w ⊗[ℚ_p] L)`. The splitting `extensionSplitting c L h` (in
`KottwitzSplitChartExtension`) identifies `G(L)` with `Q_Lˣ × Lˣ`.

The module identifies the `φ`-twisted centralizer `{g | g⁻¹ δ φ(g) = δ}` of a point `δ ∈ G(L)`
(`twistedCentralizer D.twist δ`) with the unit group of a `ℚ_p`-algebra. It then expresses
Kottwitz's normalization of Haar measures by twisted Cayley boxes
(`CentralizerTangentVolume.AssociatedTwistedHaar`, `cayleyBox D.twist` in
`KottwitzOrbitalCentralizer`) through the unit Haar measure `unitHaarOfAdditive` of that algebra.

## The twisted centralizer algebra

- `extensionChartUnitsEquiv D h : G(L) ≃* (Q_L × L)ˣ`; by `extensionChartUnitsEquiv_val` its
  value at `g` is `(π g, multiplier of g)`.
- `chartFrobenius D` is the `ℚ_p`-algebra automorphism `Φ` of `Q_L × L` acting by Frobenius on
  the coefficients in `L`. On matrices it is the entrywise `factorFrobenius`
  (`chartFrobenius_apply_fst`), and on the last factor it is `extensionFrobeniusEquiv`
  (`chartFrobenius_apply_snd`).
- `extensionChartUnitsEquiv_twist`: the chart intertwines the twist `D.twist` with `Φ`. This
  follows from `upperFactor_twist` (in `KottwitzSplitChartNormFibre`).
- `twistedChartCentralizerAlgebra D h δ` is `C'_δ = {v | δ̂ Φ(v) = v δ̂}`, where `δ̂` is the chart
  value of `δ` (`twistedCentralizerSubalgebra`, in `CentralExchangeTwisted`).
- `twistedChartCentralizerEquiv D h δ : twistedCentralizer D.twist δ ≃* C'_δˣ` is
  `twistedCentralizerMulEquiv` followed by `twistedCentralizerUnitsEquiv`.
  `twistedChartCentralizerEquiv_val` gives its values.

## Tangent vectors

In this part `L` acts on `K_w ⊗ L` through the right factor (`Algebra.TensorProduct.rightAlgebra`,
a local instance).

- `extensionSplitting_projection_algebraMap`: `π` maps scalars of `L` to scalars.
- `extensionSplitting_projection_frobenius`: `π` turns coefficient Frobenius into the
  entrywise Frobenius (`extensionChart_changeCoefficients`).
- `extensionChartTangentMap D h` sends `(Z, t)` to `(π Z, t)`. It is `ℚ_p`-linear.
- `extensionChartTangentMap_mem`: tangent vectors of the twisted centralizer
  (`IsCentralizerTangent` for Frobenius) go into `C'_δ`.
- `changeCoefficients_frobenius_algebraMap` and `isCentralizerTangent_frobenius_sum`: twisted
  tangent vectors form a `ℚ_p`-subspace.
- `coefficientFrobenius`, `chartFrobeniusMatrices` (with `_apply`, `_algebraMap` and
  `_algebraMap'`): coefficient Frobenius on `L ⊗ A` and on `Q_L`, as ring automorphisms.
- `exists_extensionChartTangentMap_eq`: every element of `C'_δ` is the image of a twisted
  tangent vector, namely `tangentOfProjection` of its components. This is the converse direction
  of `twistedCommute_iff_projection` (in `CentralExchangeTwisted`). The membership forces
  `φ(t) = t`, because the multiplier of `δ` is a unit.
- `eq_of_extensionChartTangentMap_eq` and `twistedChartCentralizerBasis` (with `_apply` and
  `_equivFun_symm`): a tangent basis of the twisted centralizer gives a `ℚ_p`-basis of `C'_δ`.

## The twisted Cayley chart

- `towerSimilitudeCayley`, on `P × S` for a field `S` over `F`: `(Z, t)` goes to
  `((1 + t/2) · cayleyMap (Z - t/2), (1 + t/2)²)`, with the Cayley map taken over `F`.
  `hasChartDerivative_towerSimilitudeCayley`: it has identity derivative over an ultrametric `F`
  with `2 ≠ 0`, for any `F`-basis. The proof is the one of `hasChartDerivative_similitudeCayley`,
  with the `F`-linear maps obtained by restricting scalars. The auxiliary results are
  `fst_ring_inverse_mk_one'` and `cayleyMap_mk_zero_fst'`.
- `ringEquiv_ringInverse` and `mul_ringInverse_of_mul_eq`: ring automorphisms commute with
  `Ring.inverse`, and `a y' = y a` with `a` a unit gives
  `a (Ring.inverse y') = (Ring.inverse y) a`.
- `towerSimilitudeCayley_mem`: the chart (with `F = ℚ_p`, `S = L`, `P = Q_L`) preserves `C'_δ`.
  For `v = (q, t) ∈ C'_δ`, Frobenius fixes `t`, and `Φ(q - t/2)` is the conjugate of `q - t/2`
  by the chart value of `δ`, so the same holds for the Cayley map.
- `twistedChartCayley` (with `_val`, `_zero`) is the restriction to `C'_δ`.
  `hasChartDerivative_twistedChartCayley` shows it has identity derivative for every `ℚ_p`-basis
  of `C'_δ`. `L` is finite over `ℚ_p` by `isCyclicAlgebra_extensionFrobeniusEquiv`.
- `two_inv_smul_eq`: halving by `2⁻¹ ∈ L` and by `2⁻¹ ∈ ℚ_p` agree on `Q_L`.
- `extensionChartUnitsEquiv_of_isCayleyPoint`: the chart value of a Cayley point of `z` is
  `towerSimilitudeCayley` at the image of `z`.
- `exists_isCayleyPoint_twistedChartCentralizer`: small twisted tangent vectors have Cayley
  points in the twisted centralizer. This comes from `exists_similitude_cayley` over `L`. The
  point lies in the twisted centralizer because its chart value lies in `C'_δ` and the chart
  intertwines the twist with `Φ`.
- `twisted_cayleyBox_eq`: the twisted Cayley box of level `m` consists of the Cayley points of
  `∑ a i • b i` with `‖a‖ ≤ ‖p‖^m` (`exists_eq_pow_mul_iff`).
- `twistedChartCentralizerEquiv_preimage_eq`: for small `ρ`, the preimage of the chart image of
  the coordinate box of radius `ρ` is the corresponding set of twisted Cayley points.

## Topology

The topologies are those of the test datum: `L` carries `D.extension.localData.topology`, and
`K_w ⊗ L` the module topology over the canonical completion (`factorTopology`).

- `isModuleTopology_of_ringEquiv`: a module topology over `R'` is also a module topology over
  `R` when `R ≃+* R'` is a homeomorphism compatible with the actions. With `baseFieldEquiv`, this
  passes from `ℚ_[p]` to `BaseField p`.
- `isModuleTopology_extensionField`, `isModuleTopology_splitPlaceField`, `isModuleTopology_factor`,
  `isModuleTopology_extensionChartAlgebra` and `isModuleTopology_twistedChartCentralizerAlgebra`:
  `L`, `K_w`, `K_w ⊗ L`, `Q_L × L` and `C'_δ` all have the `ℚ_p`-module topology.
- `continuous_extensionChartUnitsEquiv_val` and `continuous_twistedChartCentralizerEquiv`
  (from `continuous_extensionChart_apply`), and `isClosed_twistedCentralizer_twist`.

## Haar measures

`exists_map_twistedChartCentralizerEquiv_eq_smul`: let `b` be a tangent basis of the twisted
centralizer of `δ` and `μ` an additive Haar measure on `C'_δ`. There is `m₀` such that for every
`m ≥ m₀` and every Haar measure `mH` on the twisted centralizer,

`mH.map (twistedChartCentralizerEquiv D h δ) = (mH (cayleyBox D.twist δ b m) / μ X_m) • unitHaarOfAdditive C'_δ μ`,

where `X_m` is the coordinate box of radius `‖p‖^m` for `twistedChartCentralizerBasis`. The proof
is that of `exists_map_chartCentralizerEquiv_eq_smul`. The twisted centralizer is closed in the
second countable locally compact group `G(L)`, so `twistedChartCentralizerEquiv` is a
homeomorphism (`continuousMulEquivOfContinuous`). Then
`exists_map_eq_smul_unitHaarOfAdditive`, `twistedChartCentralizerEquiv_preimage_eq` and
`twisted_cayleyBox_eq` give the formula.

## Origin

At a split prime the twisted centralizer of `δ` is the unit group of `{v | δ̂ Φ(v) = v δ̂}`.
Classically this algebra is an inner form of the centralizer algebra of the norm of `δ`
(Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*
(1989), Chapter 1). The module does not use that fact. It is the twisted-side input to comparing centralizer Haar measures
normalized by one tangent volume with trace-form unit measures, for the singular orbital identity
at the split unramified charts.
