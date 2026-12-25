# Frobenius evaluation in geometric framed twists

`geometricLocalH1` proves `GeometricLocalH1Statement`, the local torus
comparison of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Lemma 8.2.4, in the pointwise formulation of `GeometricLocalH1`.

First consider an isomorphism \(e:P\to Q\) intertwining automorphisms
\(s,t\). It takes the image of \(x\mapsto x s(x)^{-1}\) onto the image of
\(y\mapsto y t(y)^{-1}\). Thus it induces an isomorphism \(d\) of
coinvariants, taking the class of \(x\) to that of \(e(x)\). Restrict
\(d\) to torsion. If each element of \(P\) has a positive period, the same
holds in \(Q\). Apply `periodicActionH1` to \(Q\) and the geometric
Frobenius generator of the absolute Galois group of the finite field.
This gives an action and an isomorphism \(c\) from locally constant
first cohomology to the torsion coinvariants of \(Q\) by evaluation.

Suppose the local comparison with the torsion coinvariants of \(P\) is
\(b\). Compose \(b\) with the restriction of \(d\) and then \(c^{-1}\).
The evaluation rule follows on representatives because \(e\) intertwines
the two class maps from rational points. Conversely, transport any
comparison satisfying that rule back along \(c\) and \(d^{-1}\).
Injectivity of \(d\) gives the rule for \(P\), so uniqueness of \(b\)
gives uniqueness of the composite.

For a torus with smooth model of geometrically connected fibres, take
\(P\) to be the Picard quotient over the completed maximal unramified
field. `completedPicard` supplies periodicity and `completedTorusComparison`
supplies inertia trivialization, the point map and the uniquely
characterized \(b\). Choose the Laurent coordinates from `laurentPicard`
uniformly in the model. The resulting transport of Picard quotients
followed by `geometricPicardProjection` gives \(e\) with target the
geometric framed twists over the power series disc. The two compatibility
identities for each factor give the required identities for the composite,
both for the class map and for geometric Frobenius.
