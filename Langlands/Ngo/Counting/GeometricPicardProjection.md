# Coefficient action and neutral projection on geometric twists

`GeometricPicardProjectionStatement` relates the description by integral
cosets in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.2.3,
to extension of framed torsors on the disc. It is an internal consequence
of the point comparison `PicardPointsTwistsStatement` and the construction
of `neutralProjection`.

Let \(E=K((t))\), for \(K\) algebraically closed, be a valued extension
of a nonarchimedean local field \(F\). Fix an isomorphism from the power
series disc to the spectrum of the valuation ring of \(E\), compatible with
the generic maps. Let \(M\) be a smooth integral model of a commutative
group scheme \(J\) over \(F\). The model on the disc is commutative by
generic commutativity and smooth by base change.

`geometricTwists` evaluates the Picard functor of this model at \(K\).
`geometricTwistClass` sends a point of \(J(E)\) to the twist framed by its loop.
The statement gives an isomorphism from the quotient by the integral
points of \(M\) over the valuation ring of \(E\) to `geometricTwists`
inducing `geometricTwistClass` on representatives.

Every \(F\)-automorphism of \(E\) preserving and reflecting integrality
induces a unique group automorphism of these twists with the prescribed
effect on generic loops. This is the condition `ActsOnGeometricTwists`.
The comparison intertwines this action with `picardAut`. This assertion
concerns groups of geometric points.

Given a bounded torus model \(D\) of \(J\), assume also that \(M\) has
geometrically connected fibres. Then `geometricNeutralProjection` is
extension of torsors by the map from \(M\) to the neutral model of \(D\)
after passage to the disc. There is a comparison on representatives for
that neutral model making the two projections commute, and extension of
torsors is surjective on geometric points.
