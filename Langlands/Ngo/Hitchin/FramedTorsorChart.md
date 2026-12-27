# The Picard group from a family of framed torsors

This is a sufficient criterion for the field case of the rigidification
in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.5.6 and
Proposition 4.5.7, pp. 62–63. The geometric inputs are explicit. The
criterion does not construct an atlas for the Picard stack.

Fix a field-valued parameter $a$, a mark $x$ and a commutative coefficient
group scheme $J$ over the base of the parameter sections. A
`FramedTorsorChart` provides a smooth scheme $U$ over the parameter field
and a framed $J_a$-torsor $P$ on the curve over $U$. The classifying map
`framedChartMap` must be representable, étale and surjective onto the
presheaf of framed classes. The other input is a quasi-compact family over
$U$ parametrizing all ordinary sections of $P$ on all tests, in the sense
of `MarkedTests.SectionFamily`.

Assume $J$ is affine, flat and locally of finite presentation. The pullback
of the chart along the unit is a scheme by representability of the chart
map. Yoneda identifies its lifting condition with equality of the class of
the restricted framed torsor and the unit class. This is equivalent to
existence of a section taking the given value at $x$. The underlying torsor
is affine over the curve, hence separated. `SectionFamily.quasiCompact`
now gives quasi-compactness of the inclusion of the identity fibre. This
constructs `FramedTorsorChart.identityFibre`.

If evaluation of group sections at $x$ is injective on all tests, framed
classes form an fppf sheaf by `rigidifiedClasses_isSheaf`. The identity
fibre criterion gives a closed diagonal, hence the immersed diagonal for
`FramedTorsorChart.atlas`. Applying `RigidifiedRepresentation.ofAtlas`
gives `representation` and `separated`. The resulting smooth separated
commutative group scheme represents framed classes, the framed groupoids
are thin, and contracted product induces the group law.

For `KostantPair.Centralizer` and its line twist, `lineRigidifiedOfChart`
and `lineRigidifiedOfChart_separated` apply this construction on a smooth
proper geometrically connected curve of relative dimension one. They use
the reduced root datum, finite free lattices, finite compatible outer
action, good characteristic and regular semisimple marked value of
`lineMarked_injective`. This supplies the injectivity on every test over
the parameter field. The framed torsor chart remains a hypothesis.
