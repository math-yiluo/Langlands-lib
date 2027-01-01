# Rational torus sums of ideal expansions

`Langlands.Global.IdealCount.TorusIdealSumStatement` gives an identity at each
positive scale, before taking any limit in the weighted ideal count theorem.
This is an internal reduction for the rational torus sum arising from double
unfolding. It applies to any finite product of multiplicative groups of number
fields, including the empty product.

Write $K_i$ for the fields, $d_i=[K_i:\mathbb Q]$, and $\sigma_i$ for their
mixed embeddings. For each index $a$ take nonzero fractional ideals $I_{ai}$
and a real coefficient $c_a$. Assume
$$
\sum_a |c_a|\prod_i (N I_{ai})^{-1}<\infty.
$$
On $t\in\prod_i K_i^\times$, `idealProfile` is the Lean `tsum`
$H(t)=\sum_a c_a\mathbf 1_{\{\forall i,\ t_i\in I_{ai}\}}$.
For $r_i<1$ and $x_i>0$ let $W_i=x_i\overline B(1,r_i)$ in the supremum
norm on mixed space. The series over $t$ below converges and satisfies
$$
\frac{1}{\prod_i x_i^{d_i}}
\sum_{t:\,\forall i,\ \sigma_i(t_i)\in W_i} H(t)
=\sum_a c_a \prod_i
\frac{\#(W_i\cap\sigma_i(I_{ai}))}{x_i^{d_i}}.
$$
Here the left summand in Lean includes the denominator and vanishes outside
the indicated windows. Each denominator is the real dilation factor to the
power of the full degree, so a complex place contributes two powers.

The identity comes from counting each product of lattices in the windows.
The radii exclude zero, so passing to multiplicative groups discards no
points. The estimate `Langlands.Global.IdealCount.count_le` controls the
absolute sum of the resulting terms by a constant times the assumed series.
This permits signed weights and requires no common bound on ideal denominators.
