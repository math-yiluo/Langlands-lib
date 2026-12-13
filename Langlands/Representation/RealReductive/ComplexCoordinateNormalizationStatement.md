# Real projections of complex coordinates with bounded logarithmic scales

`ComplexCoordinateNormalizationStatement` concerns a value $y\in\mathbb C^m$
and a real linear map $T:\mathbb R^m\to\mathbb C^m$, such as the differential
of a coordinate map. Write $M_{ij}=(Te_j)_i$. Fix natural numbers $m,B$.
There is a constant $C>0$ such that for each natural number $n$ one can
choose at most $C(n+1)^m$ real linear maps $Q:\mathbb C^m\to\mathbb R^m$
with the following property. For any $y,T$ and any positive scales $s_i$
satisfying $|y_i|\le s_i$ and $|\log s_i|\le B(n+1)$, some map in the
family satisfies
$$
 \|Qy\|_\infty<1,\qquad
 |\det_{\mathbb C} M|\le C\,|\det_{\mathbb R}(Q\circ T)|\prod_i s_i.
$$

This is a linear algebra step for volume estimates in complex coordinates
on a real group. The family can be obtained by expanding the determinant
in real and imaginary rows and rounding the logarithms of the scales.
