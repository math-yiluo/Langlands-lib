# The completed local Picard quotient

Let \(F\) be a nonarchimedean local field with separable closure \(K\),
inertia \(I\), and \(L=\widehat{K^I}\). Choose a lift of geometric
Frobenius and write \(\tau\) for its action on \(L\). Let \(T/F\) be an
affine commutative group scheme locally of finite type with a smooth
[integral model](../../GroupScheme/IntegralModel.md) \(M\) having connected
special fibre. Write \(s\) for the automorphism induced by \(\tau\) on
the [local quotient](PicardPoints.md)
\[
 P=T(L)/M(\mathcal O_L).
\]

`CompletedPicardStatement` asserts that \(\tau\) preserves and reflects
integrality, every element of \(P\) is periodic under \(s\), and \(P^s\)
is precisely the image of \(T(F)\). It supplies a Frobenius-equivariant
injection \(j:T(K)^I\to T(L)\). The condition `IsCompletedPointMap`
expresses that a point and its image are both obtained by extension of
one point over \(K^I\), using the inclusion in \(K\) and the completion
map to \(L\).

For a torus suppose given a surjection \(q:P\to X_*(T)_I\) intertwining
\(s\) and the indicated action of Frobenius on inertia coinvariants.
Assume \(d\mapsto d\,s(d)^{-1}\) is surjective on \(\ker q\).
Then every locally constant torus cocycle is a coboundary on inertia and
there is a unique isomorphism
\[
 H^1(F,T)\ \simeq\ (P_s)_{\rm tors}
\]
satisfying [the Frobenius comparison](UnramifiedComparison.md).
After killing the restriction to inertia by a change of cochain, evaluate
at the chosen lift, apply \(j\), and project to \(P_s\).

This is a version of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Lemma 8.2.4, p. 143, using torsion coinvariants for the finite-field
cohomology and the [torus comparison](TorusComparison.md). Construction
of the component map \(q\) and verification of the hypothesis on its
kernel are separate geometric inputs.
