# Strict decay from square integrability on a cone

Let \(U\) be a nonempty open subset of a finite-dimensional real normed space \(V\) with additive Haar measure. `IsForwardDirection U v` means \(v\ne 0\) and \(x+tv\in U\) for every \(x\in U\) and \(t\ge 0\). This includes directions along the walls of an open positive chamber.

Suppose a finite sum
\[
 f(x)=\sum_{\kappa\in K} P_\kappa(x)\exp(\kappa(x))
\]
is square integrable on \(U\). Here the \(\kappa\) are distinct real-linear forms with complex values and the \(P_\kappa\) are polynomial functions. For each forward direction \(v\), `IsForwardDirection.coefficient_eq_zero` gives \(P_\kappa=0\) whenever \(\operatorname{Re}\kappa(v)\ge 0\).

## Proof

1. Choose a real-linear functional \(L\) with \(L(v)=1\). Two measure-preserving shears and a swap take \((t,x)\) to \((x+tv,-L(x))\). Pull back the product of the integrable function \(\mathbf1_U |f|^2\) and a strictly positive integrable Gaussian. Fubini gives integrability along almost every parallel line, since the Gaussian factor is constant and positive on that line in the new variables. For almost every base point in \(U\), the forward ray stays in \(U\).
2. Restrict the polynomial factors to the line through each such point and collect terms with a common slope \(\kappa(v)\). By `squareIntegrableExponentialPolynomial`, a nondecaying slope has zero coefficient polynomial. Evaluation at zero gives vanishing of the sum of the corresponding terms at the base point.
3. This sum is continuous, so it vanishes on the whole open set. The open-set identity theorem `PolyExpLimit.eq_zero_of_eqOn_open` extends the equality to all of \(V\). `PolyExpLimit.eq_zero_of_sum_eq_zero` separates the original linear forms, even when several have the same slope on the chosen ray.

## Uniform estimate

`IsPolyExpWithin.decaying_exponents` keeps the original complexity bound \(\ell\) and restricts the allowed exponents to those strictly decreasing in every forward direction. For a finite set of possible exponents, a fixed list \(w_j\) of forward directions and a step \(h>0\), `exists_uniform_decay_of_memLp` gives \(\gamma>0\) and \(C\ge0\) common to all such square-integrable functions. A bound by \(M\) on the box \(u+\sum_j[0,\ell h]w_j\) implies
\[
 \left| f\left(u+\sum_j t_jw_j\right)\right|
 \le CM\exp\left(-\gamma\sum_j t_j\right)
 \qquad(t_j\ge0).
\]
The proof takes half the minimum of \(1\) and the positive decay rates of the remaining exponents along the listed directions, then applies `exists_polyExp_cone_bound`. No common lower bound is asserted for an infinite set of possible exponents.
