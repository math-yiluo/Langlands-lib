# The exponential on geometric conjugacy classes

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.1,
p. 141, uses the rational exponential and its compatibility with stable
conjugacy and subgroups. In §5.4, p. 152, the argument of the exponential
in $\varphi(y,X)$ comes from a geometric transport. The following
derived statement puts the rational graphs for different twists into a
common geometric graph.

Write $\Omega$ for the separable closure of the characteristic zero
nonarchimedean local field $F$ and $p$ for its residue characteristic.
For an affine group scheme $G$ locally of finite type over $F$,
`DiagramExpPair G X g` uses geometric points. For every matrix
representation over $F$, put $A=d\rho(X)$ and $B=\rho(g)$. Require
$$
\sum_{m\ge 0}\frac{A^m}{m!}=B,\qquad
\lim_{m\to\infty}p^{-m}\bigl(B^{p^m}-1\bigr)=A .
$$
The sum means `HasSum` and both limits use the topology induced by
the extended local norm on $\Omega$. The second identity is the
scaled limit used in `LocalExponential/GraphReduction`. It determines
the Lie argument from the group point. The first identity determines
the group point from the Lie argument. Matrix coefficients separate
points and their differentials separate tangents.

`DiagramGeometricExpStatement` asserts the existence of a
`DiagramExponential G` whose domain consists precisely of the vectors
admitting such a point. It is injective there, and the domain and map
respect geometric conjugation and the Galois action. Lean gives a total
function with unrestricted values off this domain. A homomorphism
into $G$ carries graph pairs to graph pairs by restriction of
representations.

For connected reductive $G$ satisfying `WaldspurgerGroupBound F G`,
the condition on a rational pair is equivalent to `IsTopNilpotent G X`
and `IsLieExponential G X g`. A rational point belongs to the geometric
image exactly when it is topologically unipotent. This last test allows
the initial preimage to be geometric. Injectivity and Galois equivariance
force such a preimage to descend. The statement imposes no exponential
bound over extensions of $F$ and makes no assertion of convergence on
the whole geometric Lie algebra.
