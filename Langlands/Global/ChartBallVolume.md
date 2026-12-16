# Leading volumes of balls in local coordinates

For a map $f$ from a normed space to a measurable space with measure $\mu$,
`HasBallImageVolume f μ n a` means the images of small open balls about zero
have finite mass and $\mu(f(B_r))/r^n$ tends to $a$ as $r$ decreases to zero.
Here the quotient uses the real value of the mass. The identity chart for
additive Haar measure in finite real dimension has leading coefficient the
unit ball mass. Product charts multiply coefficients and add exponents,
since the product norm is the maximum of the component norms.

The transfer argument is derived from elementary ball inclusions for use
with different parametrizations of the same orbit. Suppose $f$ and $g$
send the respective neighborhood filters at zero to the same filter. Let
$p$ take their common target to a normed space. `HasChartNorm` requires
$\|p(f(x))\|$ to differ from $\|x\|$ by at most $\delta\|x\|$ close enough
to zero for each $\delta>0$, and likewise for $g$. This follows from a
norm-preserving derivative and value zero of the composite at zero.

Given $c>1$, use $\delta=(c-1)/(c+1)$. The filter hypothesis ensures that
points of $f(B_r)$ for small $r$ have representatives under $g$ close enough
for the second estimate. Combining the estimates yields
$f(B_r)\subseteq g(B_{cr})$. Interchanging the roles of the charts and
rescaling gives

$$f(B_{r/c})\subseteq g(B_r)\subseteq f(B_{cr}).$$

`HasBallImageVolume.transfer` uses the upper inclusion for finiteness and
the two inclusions for the limit, since $a c^{-n}$ and $a c^n$ both tend to
$a$ as $c$ decreases to one. The target needs only a measurable structure.
