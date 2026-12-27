# Closed diagonal from the identity fibre of a chart

This is a derived criterion for the group of framed torsor classes motivated
by Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.5.6 and
Proposition 4.5.7, pp. 62–63. It applies to a commutative group presheaf
$G$ over a field $k$. `IdentityFibreAtlas G` gives a smooth $k$-scheme $U$
with a representable étale surjection $U\to G$ and a Cartesian square
exhibiting $Z=U\times_G\operatorname{Spec} k$ over the identity. The
morphism $i:Z\to U$ must be quasi-compact. The schemes $U$ and $Z$ can
both be non-quasi-compact.

* `closed` proves that $i$ is a closed immersion. The identity section is
  monic, so its pullback is monic. The structure map of $Z$ is étale by
  base change. Over each affine open of $U$, its preimage is quasi-compact
  and étale over the field, hence finite over the field. The affine open is
  separated over the field, so the restricted inclusion is finite. A finite
  monomorphism is a closed immersion.
* `factors` identifies factorization through $i$ with vanishing of the
  corresponding group element on any test, by the pullback property.
* `closed_diagonal` additionally assumes the underlying presheaf is an fppf
  sheaf. For two sections on a test scheme, lift their difference to the
  chart after a surjective étale base change. Their equalizer on the cover
  and on every refinement is the pullback of $i$ along the lift. The closed
  equalizer descends by
  `SpaceLimitModels.exists_closed_representsEqualizer_of_fppf_local`.
  This gives a closed immersion for the diagonal.
* `toSmoothEtaleAtlas` transports the chart and the resulting immersion of
  the diagonal along an isomorphism of the underlying presheaf with an
  fppf sheaf. Smoothness of $U$ is used for this output. The argument for
  closedness itself uses only the étale cover and identity fibre conditions.
