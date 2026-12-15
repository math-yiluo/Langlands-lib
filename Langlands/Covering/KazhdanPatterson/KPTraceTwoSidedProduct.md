# Comparing Haar integrals by two-sided translation

`kpTraceTwoSidedFactors` is the noncommutative analogue of
`kpTraceCentreFactors`. For a continuous map $j$ from a finite product of
local groups to a global group, suppose the two functions at $z j(t)^{-1}$
and $j(t)^{-1}z$ have the same residual scalar and local factors
$f_i(y_i t_i^{-1})$ and $b_i(t_i^{-1} y_i)$ respectively. The scalar and
the local points $y_i$ may depend on $z$.

For continuous compactly supported functions, with two-sided global Haar
measure and inversion-invariant local Haar measures under the stated
countability and measure hypotheses, `kpTraceTwoSidedFactors.integral`
proves

$$
\left(\prod_i \int b_i\right) \int F =
\left(\prod_i \int f_i\right) \int B.
$$

Translate $F$ on the right and $B$ on the left. Compact support of the
local weights and global functions gives the integrability needed for
Fubini. After factoring the finite product integrals, the substitution
$x \mapsto y_i x^{-1}$ identifies the two local convolutions in the same
order. No group commutativity is used.

`integral_finprod` applies this formula when the local factors agree
outside a finite set and the global functions are given on the translates
by restricted products. The common product off that set is the residual
scalar. Only the integrals on the finite set enter the formula.
