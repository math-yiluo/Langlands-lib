# First-order nonvanishing on a diagonal chart

`DiagonalChart.tangent` differentiates polynomials along the chart direction with denominators cleared. For a chart with parameter $t$ and equations $z_i^n=a_i+b_i t^n$, the direction $v$ satisfies
$$z_i^{n-1}v_i=b_i t^{n-1}v_t.$$
By the power rule, differentiation therefore kills each defining equation. The sum and product rules show by induction on the ideal span that it preserves the relation ideal.

Suppose a polynomial $p$ satisfies the chart condition `Simple`. For a field-valued point $\phi$ of the chart in the test universe with $\phi(t)\ne0$, `notMem_sq_of_simple` proves that the class of $p$ does not belong to $(\ker\phi)^2$. Indeed, pull the kernel back to the polynomial ring as $I$. The quotient map is surjective, so membership in the square would give a representative $a\in I^2$ of the same class. The product rule gives $\operatorname{tangent}(a)\in I$. The difference $p-a$ belongs to the relation ideal, hence so does its derivative. Thus both $p$ and its derivative vanish at the point, contradicting simplicity. This argument translates the polynomial test to ideal membership without choosing local coordinates on the curve.
