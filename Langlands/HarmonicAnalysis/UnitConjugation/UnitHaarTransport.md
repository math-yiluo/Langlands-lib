# Transport of self-dual and unit Haar measures along isomorphisms

The module shows that the two measure constructions used to normalize centralizer measures,
self-dual measures of bilinear forms (`pairingSelfDualMeasure`, in `SelfDualPairingTransport`)
and unit Haar measures attached to additive Haar measures (`unitHaarOfAdditive`, in
`IdentityDerivativeChartVolume`), are compatible with isomorphisms.

## Self-dual measures

`map_pairingSelfDualMeasure_of_isometry`: let `F` be a nonarchimedean local field, `V` and `W`
finite-dimensional `F`-vector spaces with their module topologies and Borel σ-algebras, `B` a
symmetric nondegenerate bilinear form on `V`, `B'` a bilinear form on `W`, and `e : V ≃ₗ[F] W`
with `B'(e x, e y) = B(x, y)`. Then `B'` is symmetric and nondegenerate, and
`(pairingSelfDualMeasure ψ B).map e = pairingSelfDualMeasure ψ B'`. This is
`map_selfDualMeasure_pairing_of_modulus_eq_one` with the identity as change of pairing.

## Unit Haar measures

Let `C` and `C'` be locally compact Hausdorff topological rings with Borel σ-algebras on them
and on their unit groups, and `e : C ≃+* C'` a ring isomorphism that is a homeomorphism.

- `unitsHomeomorphOfRingEquiv e he he'` is the homeomorphism `Units.map e : Cˣ ≃ₜ C'ˣ`
  (`unitsHomeomorphOfRingEquiv_apply`). It is continuous because the topology of the units is
  determined by the maps `u ↦ u` and `u ↦ u⁻¹` (`Units.continuous_iff`).
- `distribHaarChar_ringEquiv`: `distribHaarChar C' (e u) = distribHaarChar C u` for units `u`.
  The pushforward `μ'` of an additive Haar measure `μ` on `C` is an additive Haar measure on `C'`.
  For a compact neighbourhood `s` of `0`, `e(u) · e(s) = e(u · s)`, so
  `μ'(e(u) · e(s)) = μ(u · s) = Δ(u) μ(s) = Δ(u) μ'(e(s))` (`distribHaarChar_mul`). Then
  `distribHaarChar_eq_of_measure_smul_eq_mul` identifies the modulus.
- `map_unitHaarOfAdditive_ringEquiv`: if `Units.val` is an open embedding for `C` and for `C'`,
  then `(unitHaarOfAdditive C μ).map (Units.map e) = unitHaarOfAdditive C' (μ.map e)`. The
  restriction of `μ.map e` to the units is the image of the restriction of `μ`, because
  `Units.val ∘ Units.map e = e ∘ Units.val`. The densities `distribHaarChar⁻¹` correspond by the
  previous result. For finite-dimensional algebras over a local field with their module
  topologies, `Units.val` is an open embedding (`Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal`).

## Use

The centralizer algebras of the split unramified charts are products of the commutants of
their matrix coordinates, through algebra isomorphisms that carry the trace forms to orthogonal
sums. These results move the self-dual normalized unit measures along such isomorphisms. In the
singular orbital comparison of unramified base change, the centralizer measures are normalized
by self-dual measures of trace forms (Arthur–Clozel, *Simple Algebras, Base Change, and the
Advanced Theory of the Trace Formula* (1989), Chapter 1).
