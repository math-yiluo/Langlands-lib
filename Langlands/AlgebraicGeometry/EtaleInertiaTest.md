# Detecting inertia by finite étale covers

`Langlands.AlgebraicGeometry.EtaleInertiaTestStatement` is a reduction
for the inertia inclusion in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, Lemma 5.4.5 (published edition, pp. 96–97). It uses the two
descriptions of the pair in §§5.4.1–2 (p. 95). It concerns one normal
cover over an algebraically closed field.

Let \(X\) be a smooth connected curve and \(\pi:C\to X\) a finite map
with \(C\) normal. A finite group \(G\) acts over \(X\). Over an open
\(U\) whose inverse image is dense, the map is étale and the action is
simply transitive on geometric fibres. Fix a field-valued point \(c\)
over \(U\) with values in the given algebraically closed field.
Write \(I\) and \(W\) for the inertia and stabilizer of its component.

For a finite étale map \(E\to X\) pointed by \(e\) over \(\pi(c)\),
`markedPullbackTest` consists of the \(g\) for which \((c,e)\) and
\((gc,e)\) lie in the same connected component of \(C\times_X E\).
`SameComponentOver` uses actual morphisms into the fibre product so
that the two coordinates determine the lifted points. The statement
asserts

\[
 I\ \subseteq\ \operatorname{markedPullbackTest}(E,e)\ \subseteq\ W
\]

for every such cover, with equality on the left for some cover.

One route is to restrict the fibre product to \(U\). Normality and
density preserve its component test there. In fundamental group terms
the test asks whether an element of \(\pi_1(U)\) moving \(c\) to \(gc\)
can be chosen to fix \(e\). Elements in the kernel of the map to
\(\pi_1(X)\) fix every such \(e\), which gives the first inclusion by
§5.4.2. Projection gives the second. For each \(g\) outside \(I\),
the compact set of elements moving \(c\) to \(gc\) has image in
\(\pi_1(X)\) avoiding the identity. Choose an open subgroup avoiding
all these finitely many images and take the associated pointed cover.

This formulation permits testing the specialization of inertia by
connected components after pullback along a fixed cover of the curve.
The statement makes no assertion about lifting individual fixed points
through degenerations.
