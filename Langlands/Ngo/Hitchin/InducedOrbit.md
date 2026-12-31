# Constructing a quotient family by extension of structure group

In the framed presentation of the residual quotient of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Proposition 4.15.1, p. 85, a family
of global torsors may carry a torsor of frames without a chosen section.
This module gives an internal construction to pass from such auxiliary
torsors to objects of a larger quotient.

Let $G$ be flat and locally of finite presentation and act on $Z$ over
$S$. Suppose $i:P\to Q$ is a map from an $H$-torsor to a $G$-torsor
equivariant along $\varphi:H\to G$. If $c:P\to Z$ satisfies the same
equivariance, `Along.exists_equivariant` extends $c$ to a $G$-equivariant
map on $Q$. The proof uses `Along.twist`, which realizes $Q$ by the map
$(p,g)\mapsto g i(p)$. The map $(p,g)\mapsto g c(p)$ is invariant under
$(p,g)\mapsto (hp,g\varphi(h)^{-1})$ and equivariant for left translation
on the second factor. It therefore descends by
`TwistedTorsor.existsUnique_equivariant`. Setting $g=1$ verifies the
restriction to $P$.

`QuotientObject.exists_inducedFamily` applies this over a test $X$ over
$S$ with $H$ over $X$ and $\varphi:H\to G_X$. Assume $H$ affine over
$X$ and $G$ affine over $S$. For $P$ and $c:P\to Z_X$ as above,
`Along.exists_extension` supplies $Q$ and $i$, so the extended map gives
a family in the quotient of $Z$ by $G$. Over every further test $Y\to X$
with a point $s$ of $P$ the restriction is isomorphic to the orbit object
of the value of $c$ at $s$. Indeed, $i(s)$ is a point of $Q$ with that
value, and `pullIsoOfPoint` uses the section description of arrows from
an orbit object to give the isomorphism.
