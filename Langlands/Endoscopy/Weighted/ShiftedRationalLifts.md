# Rational conjugation of the shifted Lie factor

In the refinement of Waldspurger, *Stabilisation de la formule des traces tordue IV*, §5.4, (5)–(6), one conjugates the covering Lie argument by the inverse of a representative of a right coset. This module computes the corresponding character directly from the Lie orbit factor. Identifying it with the restriction of the ambient character is a separate comparison.

## Action after scalar extension

`ShiftedClass.decomposition` chooses lifts of rational points of the lower Levi as in `LeviGeometricLifts`. For any such decomposition, write the geometric extension of $r$ as $z_r f(s_r)$ with $z_r$ central. If $A$ is a projection of the shifted class, its action on the upper Lie algebra satisfies

$$
df(r\cdot y)+Z=\operatorname{Ad}(r)(df(y)+Z).
$$

`Projection.differential_act` cancels the central summand using the transported central parameter. Scalar extension then commutes with the differential and the adjoint action. The scheme centre acts trivially, so the two vectors $\overline{r\cdot y}$ and $\operatorname{Ad}(s_r)\bar y$ have the same differential image. Injectivity of the geometric differential gives `Projection.extend_act`.

## Right conjugation

For a pinned chart $P$, `PinnedChart.weight` is the inverse of the adjoint character of its geometric orbit factor evaluated on the chosen lift. The multiplication defects are central, which gives a character on rational points. `PinnedChart.factor_inverse` applies `RationalLifts.factor_inverse` to scalar extension and the action just proved. It gives

$$
\Delta_P(r^{-1}\cdot y)=\operatorname{weight}_P(r)\,\Delta_P(y).
$$

In `PinnedChart.factor_point`, $y$ is the projection of the ordinary representative and $r$ is exactly `scOrbitTransporter` for the given refined index. The left side uses `Projection.point`, so there is no second choice of coset representative.
