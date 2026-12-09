# Cohomology and stalks under closed analytic direct image

Let \(i:X\to Y\) be a closed immersion of schemes over \(\mathbb C\), and let
\(F\) be a holomorphic module on \(X(\mathbb C)\). For each degree \(q\),
`ComplexAnalyticClosedPushforwardCohomologyStatement` asserts a complex-linear
isomorphism \(H^q(Y(\mathbb C),i_*F)\cong H^q(X(\mathbb C),F)\).
Here cohomology is taken on the sheaves of complex vector spaces underlying the
holomorphic modules. On each open of \(Y(\mathbb C)\), this forgetful passage
commutes with direct image because the sections are those on its inverse image
and pullback preserves constant holomorphic functions. The proof uses the
sectionwise identity, then the cohomology comparison for a closed embedding of
topological spaces. A closed immersion induces such an embedding on complex
points.

For a map inducing the subspace topology on complex points,
`surjective_stalkMap_complexModulePushforward_iff` compares the stalk of a
morphism on the source with the stalk of its direct image at the image point.
The canonical stalk comparisons on underlying abelian groups are isomorphisms
because the inverse images of neighborhoods of the image point form a
neighborhood basis at the source point. The square commutes on germs, so the
stalk map is surjective exactly when its direct image stalk map is surjective.
