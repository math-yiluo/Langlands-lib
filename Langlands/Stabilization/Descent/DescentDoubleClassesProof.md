# Proof of the double-class parametrization

`Langlands.Stabilization.Descent.descentDoubleClasses` proves
`DescentDoubleClassesStatement`, the parametrization in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.7.3, p. 875 and VII.7.5(6)–(7), p. 879.

Write $z_x$ for the chosen lift of the boundary of $x$ to $I$. The
boundary formula $j(z_x(\sigma))=x\sigma(x)^{-1}$, the first part of
the statement, is the specification of this choice (`boundary_val`).
Suppose $z_y(\sigma)=a^{-1}z_x(\sigma)\sigma(a)$ for every $\sigma$.
Applying $j$ and substituting the two boundaries gives

$$
y\sigma(y)^{-1}=j(a)^{-1}x\sigma(x)^{-1}\sigma(j(a)).
$$

Rearranging shows that $k=x^{-1}j(a)y$ is fixed, so
$y=j(a)^{-1}xk$. Conversely, if $y=j(a)xk$ with $k$ fixed, expansion
of the boundary and injectivity of $j$ give the change of cochain by
$a^{-1}$. This is the equality criterion `same_class`.

The image of $z_y$ in the ambient group becomes the trivial cocycle
by the change of cochain $y$. Conversely, given a locally constant
representative $z$ whose image is trivial in cohomology, choose $y$
with $1=y^{-1}j(z(\sigma))\sigma(y)$. Then $y$ lies in the descent
set and $z_y=z$ by injectivity of $j$. This proves `range_class`.

Choose a representative of each double class in the image and take
its invariant. The equality criterion makes the map independent of
this choice and injective, and the range calculation gives surjectivity.
For the restriction, equality of the two sets of double classes gives
both inclusions of their sets of invariants. Injectivity on the chosen
representatives follows again from the equality criterion.
