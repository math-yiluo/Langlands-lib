# Smoothness of affine-chart Weil restrictions

This module proves that the glued Weil restriction
`affineChartWeilRestriction A B Y` of a smooth scheme is smooth. This is
the smoothness clause of Proposition 5 in §7.6 of S. Bosch,
W. Lütkebohmert and M. Raynaud, *Néron models*, Springer, 1990 (registered
as `bosch-lutkebohmert-raynaud-1990-neron-models`, SHA-256
`16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`),
printed p. 195 (PDF p. 202). The book proves it with the infinitesimal
lifting criterion. The proof here is chart by chart instead and uses the
smoothness of the representing algebra, which the Library already proves.

## Setting

All rings and schemes lie in a common universe `u`. `A` and `B` are
commutative rings, and `B` is an `A`-algebra that is finite and projective
as an `A`-module. `Y` is a scheme over `Spec B` whose structure morphism is
locally of finite type.

## Declarations

- `Langlands.Algebra.weilRestrictionFiniteType_smooth`: if `C` is a smooth
  `B`-algebra, then the finite-type Weil algebra
  `WeilRestrictionFiniteType A B C` is smooth over `A`. A smooth algebra is
  finitely presented, so `WeilRestrictionFiniteType.finitePresentationAlgEquiv`
  identifies this algebra with `Langlands.Algebra.WeilRestriction A B C`.
  That algebra is smooth by the instance
  `Langlands.Algebra.WeilRestriction.instSmooth`, and
  `Algebra.Smooth.of_equiv` transports smoothness along the isomorphism.
- `affineWeilRestriction_smooth` (instance): for an affine `X` over
  `Spec B`, locally of finite type and smooth, the affine Weil restriction
  `affineWeilRestriction A B X` has smooth structure morphism. By
  definition this morphism is `Spec` of the algebra map from `A` to
  `WeilRestrictionFiniteType A B (AffineCoordinateRing B X)`. The
  coordinate ring `AffineCoordinateRing B X` is a smooth `B`-algebra by the
  Library instance `Langlands.AlgebraicGeometry.PointTopology.affineCoordinate_smooth`
  (module `Langlands.GroupScheme.AffineWeilSmooth`), so the algebra map is
  smooth by `weilRestrictionFiniteType_smooth`, and smoothness of `Spec` of
  a ring map is equivalent to smoothness of the ring map
  (`HasRingHomProperty.Spec_iff`).
- `openOver_smooth` (instance): the restriction `openOver B Y U` of a
  smooth `Y` to an open subscheme `U` is smooth, being the composite of an
  open immersion with `Y.hom`.
- `affineChartWeilRestriction_smooth` (instance): if `Y` is smooth, so is
  `affineChartWeilRestriction A B Y`. Smoothness is local on the source,
  and `affineChartWeilRestrictionOpenCover A B Y` covers the glued scheme by
  the charts `affineWeilRestriction A B (openOver B Y U)`, one for each
  affine open `U` of `Y`. Each chart map followed by the structure morphism
  is the chart's own structure morphism (`Over.w`), which is smooth by the
  previous instances.

No separatedness or finite-neighborhood hypothesis is needed for these
statements: they concern the glued scheme itself, not its universal
property.
