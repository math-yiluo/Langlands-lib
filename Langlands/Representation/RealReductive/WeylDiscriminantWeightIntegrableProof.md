# Weighted integrability of the reciprocal Weyl denominator

For a real reductive group $G$ of inner type, `weylDiscriminantWeightIntegrable`
proves that for each choice of Iwasawa coordinates and Haar measure on
$H={}^0G$, there is a real $r\ge 0$ such that
$$
\int_H \Xi_d(g)(1+\sigma(g))^{-r}|D_G(g)|^{-1/2}\,d\mu(g)<\infty.
$$
The reciprocal is taken in the extended nonnegative reals, including at
zeros of the discriminant. The argument uses the geometry of regular
conjugacy classes and polynomial charts throughout.

## A finite cover by regular Cartan conjugates

First work with any group of inner type that equals its own norm-one
group. Choose finitely many representatives of Cartan subalgebras up to
conjugacy, then conjugate each to a theta-stable one. For a regular $g$,
its fixed Lie algebra is Cartan by
`isCartanSubalgebra_fixedSubalgebra_of_innerType`, and $g$ belongs to the
corresponding Cartan subgroup. If $z$ conjugates this Lie algebra to a
chosen representative, `cartanSubgroup_conjSubalgebra` places $zgz^{-1}$
in the associated subgroup. Conjugation preserves regularity.

Apply the cover to the reductive structure on $H$, using
`zeroReductive_isInnerType` and `zeroGroup_zeroReductive`. Regularity there
agrees with regularity in $G$ by `isRegular_zeroReductive_iff`. This applies
to every component of $H$.

## Combining the chart estimates

Fix one basis of the Lie algebra of $H$. For each representative,
`cartanScaledCharts` supplies finitely many polynomial charts for the
translated product of exponentials in that basis. On the ball
$\sigma(g)<n+1$ the chosen chart has coordinates $z_j$, determinant $J$
and positive scales $s_j$ satisfying
$$
|z_j|\le s_j,\qquad |\log s_j|\le B(n+1),\qquad
\Xi_d(g)\prod_j s_j<C(n+1)^b |J|\sqrt{|D_G(g)|}.
$$
Take common upper bounds for $B,b,C$ over the finite family, enlarging
$C$ to at least one. Since $n+1\ge 1$, these bounds preserve the inequalities.

Index all charts by pairs consisting of a Cartan index and a chart index.
`polynomialChartFamily` puts the lifts into a common space with one
polynomial map. It preserves the coordinates, determinant and tangent
condition. Compose the resulting matrix projection with a left inverse of
the injective map $H\to A$ given by the underlying value of `toUnits`.
On the local lift this recovers the translated product of exponentials.
Reindexing the pairs by a finite ordinal gives `HasWeylDiscriminantComplexCharts`.

Finally `weylDiscriminantComplexCharts` converts the scaled bound to real
charts with a polynomial bound on the number of choices and the Jacobian
loss. `weylDiscriminantChartReduction` bounds the weighted volume of
regular balls and chooses the decay exponent so the shell bounds are
summable. Its Haar nullity result for the singular set allows the extended
reciprocal in the integral over all of $H$.
