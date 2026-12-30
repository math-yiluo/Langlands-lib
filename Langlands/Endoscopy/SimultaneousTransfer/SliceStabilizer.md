# Full geometric stabilizers on a regular slice

`RegularSlice.geometricStabilizer` is the group of points over the
algebraic closure fixing the scalar extension of a rational point $p$
under twisted conjugation. For a regular model at $p$ this group is
abelian by base change of the representing full centralizer.

`geometricStabilizer_near` treats a connected reductive group over a
nonarchimedean local field of characteristic zero with a twist of finite
geometric outer order. For $z$ sufficiently close to the identity in the
rational twisted stabilizer of $p$, the geometric stabilizers of $zp$ and
$p$ are equal. The equality concerns point groups, including all components.
This is a derived slice lemma for the strong regularity condition in the
local transfer problem of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, I.2.4 (pp. 34–35) and I.4.11(i) (pp. 95–96).

Let $\sigma$ be the base-changed twisted adjoint action at $p$. As in
`RegularCompact`, the invariant Borel pair and the inner power of
$\sigma$ give a torus containing both an element implementing that power
and all fixed points. Here the diagonal embedding $R$ is used on **all**
geometric points. Write $S$ for the diagonal matrix implementing the
power $\sigma^m$, where $m>0$.

For $\sigma(z)=z$, the stabilizer equation $x^{-1}z\sigma(x)=z$ implies
that $R(x)$ commutes with $R(z)^m S$ by iterating the equation. This
product is diagonal. Distinct diagonal entries of $S$ stay distinct in
the product near $z=1$. Comparing entries of the commutation equation
then shows that $R(x)$ commutes with $S$, hence with $R(z)^m$.
The divided difference `MatrixRecovery.powerSlope` at $(1,1)$ equals
$m\ne 0$, so near the identity equal $m$th powers of diagonal entries
imply equal entries. The same comparison now gives commutation with
$R(z)$. Injectivity of $R$ and the stabilizer equation give
$\sigma(x)=x$. This proves `DiagonalPower.fixed_near`. Pull back the
neighborhood along the continuous scalar extension of rational points.
The reverse inclusion follows from commutativity of the original full
geometric stabilizer.
