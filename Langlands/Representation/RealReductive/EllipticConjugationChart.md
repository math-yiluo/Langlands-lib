# A uniform average of conjugates

`EllipticConjugation.average_bound` estimates the integral of a measurable
nonnegative right $K$-invariant function $w$ at conjugates of $y$ by
$\exp(X)x$, with $X$ in a fixed compact neighbourhood of zero. For $y$ in a
compact set $C$ of elements with compact centralizers, this integral is at
most a constant times

$$\int_T w(x^{-1}g x)\,dg,$$

where $T=C\exp(\overline B(0,1))$. All the choices are uniform in $x,y,w$.
Both measures may be arbitrary Haar measures on their respective groups.
The argument below derives this estimate directly from the inverse function
theorem and change of variables in a finite-dimensional real vector space.

Take the operators $P,D$ of `EllipticConjugationDifferential`. For a pair
$t=(L,M)$ of linear maps write

$$ f_t(X)=\exp(LX)\exp(X)\exp(MX). $$

Use $L=-\operatorname{Ad}(y^{-1})$ and $M=PD$. Then $x^{-1}yf_t(X)x$ is
the desired conjugate times $x^{-1}\exp(PDX)x\in K$. Thus the correction
leaves $w$ unchanged, and the derivative $L+1+M$ is invertible.

For $v$ close to the identity use the identity exponential chart to write
$f_t(X)v^{-1}=\exp(F(t,v,X))$. To apply ordinary calculus, allow the ambient
algebra element representing $v^{-1}$ to vary freely. Compose multiplication
and exponentials in the algebra with the local inverse to the exponential
and a linear projection to the Lie algebra. This gives a jointly smooth
formula near the base point, with $X$-derivative $L+1+M$ at $v=1,X=0$.
Keeping the parameters as the first coordinates of the map gives a block
triangular derivative with invertible diagonal. The inverse function theorem
and continuity of the determinant give common neighbourhoods where the
slices are injective, take values in the closed unit ball, and have absolute
Jacobian at least $c>0$.

For a nonnegative measurable $W$, change variables in each such slice to get

$$ c\int_U W(f_t(X))\,dX \le
   \int_{\overline B(0,1)} W(\exp(Z)v)\,dZ. $$

Integrate in $v$ over a compact identity neighbourhood of positive measure.
Tonelli's theorem and left invariance bound the right side by the volume of
the ball times the Haar integral of $W$. Apply this to the left translate by
$y$ of $g\mapsto 1_T(g)w(x^{-1}gx)$. The chart at $v=1$ ensures the cutoff
is one where needed. Each base pair $(y,P)$ admits these estimates locally
with $D$ fixed. Compact induction over $C$ times the compact family of maps
$P$ intersects the averaging neighbourhoods and takes the maximum of the
constants. Finally shrink to a compact neighbourhood of zero.
