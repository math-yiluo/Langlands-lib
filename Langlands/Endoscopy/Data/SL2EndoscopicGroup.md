# The norm-one torus as the elliptic endoscopic group of SL₂

Let \(E/F\) be a quadratic field extension in characteristic zero. Fix a
separable closure \(K\), an embedding \(\tau:E\to K\) over \(F\), and a
continuous homomorphism \(q:W\to\operatorname{Gal}(K/F)\) with dense image.
Write \(H=\ker(N_{E/F}:\operatorname{Res}_{E/F}\mathbb G_m\to\mathbb G_m)\).
The datum `quadraticDatum` uses the three-dimensional matrix realization
of the dual of \(\mathrm{SL}_2\).

`quadraticPinnedSection` assigns to \(w\) the identity when \(q(w)\) fixes
\(\tau\) and the chosen Weyl representative otherwise. The pair of that
matrix and \(w\) lies in the endoscopic extension. Its conjugation on the
image of `dualEmbedding` realizes the action on the dual of \(H\), by the
calculation `dualEmbedding_action`.

`quadratic_isEndoscopicGroup` verifies `IsEndoscopicGroup` for the
rational splitting of \(H\) with torus inclusion the identity. The image
of the dual torus exhausts the kernel of the projection to \(W\). In
particular it contains its own centralizer in this kernel. To exclude
roots, `eq_one_of_dualRootHom_of_range` uses the commutativity of that
image. If a torus point takes the value \(z\ne1\) on a weight, a root
homomorphism \(u\) of that weight satisfies \(u(zc)=u(c)\). Taking
\(c=d/(z-1)\) gives \(u(d)=1\) for every \(d\in\mathbb C\). For every
nonzero weight \(y\), the point \(y\mapsto 2^{\mathrm{quadraticCoordinate}(y)}\)
detects \(y\), as seen by taking norms. The root system on the group
side is empty too. The section's multiplication law and action now give
`quadratic_isLGroupSplitting`.

Given a maximal torus \(T\) in a choice for the algebraic fundamental
group and an \(F\)-isomorphism \(i:T\simeq H\),
`quadratic_isAdmissibleDualEmbedding` proves the dual formula for
\(f=i^{-1}\). The cocharacter map for `quadraticMatchedTorus` is precisely
composition with \(f_K\), since the identification on the \(H\) side is
the identity. This assertion leaves `IsAdmissibleEmbedding` on the group
side to be verified separately.

The construction specializes Langlands–Shelstad, *On the definition of
transfer factors*, §§1.2–1.3, to the datum in Kaletha, *Lectures on the
Stable Trace Formula with Emphasis on SL₂*, Examples 3.14 and 3.37.
`SL2NormOneDual` describes the change of coordinates for the Weyl
representative.
