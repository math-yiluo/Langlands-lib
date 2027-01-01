# Monomial lifts for signed assignments

`PrincipalCuts.MonomialLiftsStatement` supplies a matrix criterion for
`PairedDiagonal.lifts` of `LocalPrincipalSignedNorm`. This is an internal
step in the chamber comparison for principal transfer, motivated by the
Levi comparisons in Xu (2017), Appendix A, pp. 946–950. The
criterion and the matrix computation are derived here.

Write $\rho$ for the single representation of a `WeightMatrices` family
and $\theta$ for the geometric twist on points. The geometric image of
the Levi must contain the shift of the twisted origin. Suppose $\rho(p)$
is diagonal. If $\rho(x)$ is monomial with column $i$ supported in row
$\sigma(i)$ and $\rho(\theta(x))$ vanishes outside the same positions,
then $x^{-1}p\theta(x)$ lies in the twisted Levi image. If the matrix
value at $p$ has diagonal $d\circ\tau$, this gives a lift of the signed
assignment $s$ whenever $\tau\circ\sigma$ equals `row k s`.

For paired coordinates and a surjective representation intertwining the
pinned GL involution with trivial field action, suppose the value at $p$
is $\rho(p)\rho(\theta(p))$. Given unit diagonal entries $t_i$ of
$\rho(p)$, the statement produces the paired diagonal
$d_i=t_i/t_{i^{\rm rev}}$ of that value and lifts every signed assignment.
The conclusion is geometric. Rational descent and compatibility with the
ordinary target torus map require separate arguments.
