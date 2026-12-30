# A scaled sequence for any line of equal valuation

`LogLine.scaledArc` is a refinement of the restriction argument for
logarithmic germs in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.3.1, pp. 276–278 and II.4.6–8, pp. 306–309.
The computation separates the arithmetic problem of finding a line from
the analytic problem of normalizing its parameter. It takes place over a
nonarchimedean local field $F$ of characteristic zero. There is no bound
on the residue characteristic $p$ in this computation. The hypothesis
that a `LogLine` exists is essential to the argument.

Write $w$ for the direction and $d$ for its nonzero integer multiplier.
`scaledUnit` uses

$$x_k=1+\frac{p^k}{2d}.$$

A zero term is replaced by one. The powers of $p$ tend to zero, so this
replacement does not affect the tail. The point `scaledPoint` has
coordinates $x_k^{w_i}$. In particular it tends to the identity.

For an integer $n$, near one the norm of $x^n-x^{-n}$ is exactly
$|2n|_F |x-1|_F$. Indeed $|x^n|_F=1$ there, and multiplication by $x^n$
reduces the formula to `zpow_distance` at $n+n$. On a root of the family
we have $n=dm$ with $m$ prime to $p$. Hence all the signed differences
have norm $|p|_F^k$ eventually, even when $2d$ is divisible by $p$.
Finiteness allows a single threshold for all the roots. This also proves
regularity, and `LogLine.admissible` supplies the distance bound for the
error estimates.

The logarithm on each root is now $k\log|p|_F$. A product of $n>0$
factors evaluates to the polynomial $(X\log|p|_F)^n$ at $k$. Linear
extension gives the same assertion with zero constant coefficient on
the positive span. Adding the prescribed constant and using eventual
generic equality gives the polynomial part of `scaledArc`.
`ShiftArc.separates` compares the resulting polynomial for a constant in
the positive span with the constant polynomial by asymptotic uniqueness.

`map_scaledArc` treats a torus map with exponent matrix $D$. If the
target line has direction $Dw$ and the same $d$, the two sequences use
exactly the same parameter at every index. The equality of the mapped
points follows by evaluation of the transposed character. The separate
lemma `isRadius_coordinateRadius` verifies the radius hypothesis for
using the shift expansions on each torus.
