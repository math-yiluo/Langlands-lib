# Reduction of the twisted Levi Jacobian to filtered coordinates

`LeviJacobianReductionStatement` says that the existence of `LeviCoordinates.ExpCoordinates` for every datum in `LeviJacobianStatement` implies that statement. Both sides use characteristic-zero nonarchimedean local fields, affine ambient and Levi group schemes locally of finite type, and the hypotheses packaged in `LeviCoordinates`. The implication is proved by `leviJacobian_of_expCoordinates`. Existence of the coordinates is its hypothesis.

The pointwise form `LeviCoordinates.jacobian_of_coordinates` fixes one datum $L$ with these coordinates. Write $U$ for the rational radical of the chart, $E:F^d\to U$ for the homeomorphism, and $e$ for the linear identification of the radical Lie algebra with $F^d$. Local compactness and second countability of $F^d$ transfer to $U$ by $E$.

Fix a rational Levi point $y$. Write $A$ and $B$ for the Lie maps induced by `L.action y` and its inverse. The coordinate hypothesis supplies a filtration for this $y$ and identifies the automorphism `L.chart.adU y` and its inverse with $A'=eAe^{-1}$ and $B'=eBe^{-1}$. Apply `ParabolicChart.map_action_and_commutator` from `FilteredJacobian`.

* The automorphism pushes Haar to $|\det A'|_F^{-1}$ times itself. By `LinearMap.det_conj` this determinant equals $\det A$. Comparing with the chart modulus using `ParabolicChart.scale_unique` gives `L.chart.root y ^ 2 = L.modulus y` for every $y$.
* When `L.Toral y` holds, a vector fixed by $A'$ pulls back to one fixed by $A$, which vanishes by `LeviCoordinates.lie_fixed_eq_zero` from `RadicalFixed`. Consequently the commutator pushes Haar to $|\det(1-B')|_F^{-1}$ times itself, and the absolute determinant is positive. Since $1-B'=e(1-B)e^{-1}$, the absolute determinant is `L.jac y`. The orbit argument `ParabolicChart.jacobian_of_map` from `ParabolicJacobian` now gives `L.chart.Jacobian y (L.jac y)`, including the constancy of the root along the orbit.

All absolute values here use `LocalField.residueNormalizedAbsoluteValue`. No choice of Haar normalization on the radical enters the conclusion.
