# Factoring the diagonal image through two block tensors

`RealDiagonalFactorImageStatement` gives a sufficient criterion for `RealExteriorDiagonalImage`. It is a linear algebra step in the one-sided translation argument of `RealDiagonalShiftReduction`.

Let $V,W$ be the compact-finite spaces of the two inducing blocks and $V',W'$ the corresponding comparison spaces. Take compact equivariant injections $i:V'\to V\otimes E$, $j:W'\to W\otimes H$, and $k:E\otimes H\to F$, with $F$ the ambient exterior translation coefficient. Assume that the first block projector acts by zero on the image of $k$. The map $c$ called `realDiagonalAttach` sends $(v\otimes e)\otimes(w\otimes h)$ to $(v\otimes w)\otimes k(e\otimes h)$.

Fix a paired character with the given support. Consider the action of the ambient center through `realInducedCenterProjection` and `realDiagonalTensorAction`. Suppose two central elements $z,w$ have character value one. Assume that $z$ carries the full tensor into the range of $c$, and that for some linear maps $r:V\otimes E\to V'$ and $t:W\otimes H\to W'$ the element $w$ sends $c(a\otimes b)$ to $c(i(r(a))\otimes j(t(b)))$. These are hypotheses on the two operators, with no requirement that $r,t$ be retractions.

`realDiagonalFactorImage` uses `realDiagonalTensorAction_spec` for the Lie action. The compact injection is `realLeviTensorInjection`, whose equivariance and degree follow from those of the given maps. After separating the Levi factors its range is exactly the range of $c\circ(i\otimes j)$, since the change of coordinates on the comparison side is surjective. By tensor induction $w$ sends the image of $c$ into that range. Multiplicativity of the projection and the enveloping action now gives the desired containment for $wz$.
