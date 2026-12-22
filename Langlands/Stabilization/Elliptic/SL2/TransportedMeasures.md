# Centralizer measures transported from the adelic norm-one tori

The module `Langlands.Stabilization.Elliptic.SL2.TransportedMeasures` carries the
measure of a volume on the adelic norm-one torus to the centralizer of a regular
elliptic adelic point of `SL₂`, along the identification `centralizerEquiv` of
`Langlands.Stabilization.Elliptic.SL2.TorusCentralizer`, and shows that the result
does not depend on the transporter, nor on replacing the torus point by its inverse.
This is how the regular elliptic terms of the trace formula for `SL₂` normalize the
centralizer measures: the centralizer of a regular elliptic element is a maximal
torus, and its Haar measure is taken from the one fixed on that torus.

## Measures on commutative groups

- `isMulRightInvariant_of_commute`: a left-invariant measure on a commutative group is
  right invariant.
- `map_haar_regular_rightInvariant`: the image of a regular Haar measure of a
  commutative topological group under an isomorphism of topological groups is a
  regular Haar measure that is also right invariant.

## Torus points over the adeles

For `d : F` over a number field `F`:

- `adelicTorusPoint z` is the image of `z : Torus d` in
  `Torus (algebraMap F (Adeles F) d)` under the diagonal embedding `diagonal F`.
- `map_embed_eq`: applying `diagonal F` to the entries of `embed d z` gives
  `embed _ (adelicTorusPoint z)`.
- `isUnit_adelicTorusPoint_im`: if the coefficient `b` of `z` is nonzero, the coefficient
  of `adelicTorusPoint z` is a unit of the adeles.
- `adelicTorusPoint_inv`: the map commutes with inversion.

## Independence of choices

Let `x` be an adelic point of `SL₂`, `zA` a point of the adelic norm-one torus whose
coefficient `b` is a unit, and `g ∈ GL₂(𝔸_F)` with
`conjSL g (embed _ zA) = coordinates F (Adeles F) x`. For a measure `m` on the adelic
points of the torus:

- `map_centralizerEquiv_congr`: the image of `m` under `centralizerEquiv` depends only
  on the homomorphism `centralizerHom g`.
- `map_centralizerEquiv_eq`: two transporters of the same point give the same image,
  by `centralizerHom_eq_of_conjSL_eq`.
- `map_centralizerEquiv_inv`: if `m` is a Haar measure, a transporter `g'` of the
  inverse point `zA⁻¹` gives the same image as `g`. Indeed `g' · diag(1, -1)`
  transports `zA` (`conjSL_mul_reflection`), so the identification for `g'` is the one
  for `g` composed with inversion (`centralizerHom_mul_reflection`), and a Haar measure
  on a commutative group is invariant under inversion (`Measure.map_inv_eq_self` of
  Mathlib, applied with `torusCommGroup`).
- `conjSL_twistedConj` and `centralizerHom_conj`: if `g` transports `zA` to `x`, then
  `(coordinates y)⁻¹ · g` transports `zA` to the conjugate `twistedConj (MonoidHom.id _) y x`,
  and its homomorphism is `w ↦ y⁻¹ · centralizerHom g w · y`.

## The transported measure

- `transportedMeasure V hb hg` is the image of the measure `V.full` of a volume `V` on
  the norm-one torus scheme (an `AdelicVolume` of
  `Langlands.Stabilization.Elliptic.AdelicVolume`) under `centralizerEquiv hb hg`.
- `transportedMeasure_properties`: it is a regular Haar measure and right invariant, by
  `map_haar_regular_rightInvariant` and `torus_mul_comm`.
- `transportedMeasure_eq`: transporters `g` of `zA` and `g'` of `zA'` give the same
  measure whenever `zA' = zA` or `zA' = zA⁻¹`.
- `transportedMeasure_twistedConj`: the measure transported to the conjugate of `x` by
  `y` is the image of the measure transported to `x` under the conjugation isomorphism
  `twistedCentralizerConj (MonoidHom.id _) x y` of the centralizers.
