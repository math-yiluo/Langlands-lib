# Degree on connected families of line bundles

For a scheme $Y$ over a field $k$ and a map $i:X\to Y$ with $X$ integral,
proper over $k$ and of dimension at most one, `Multidegree.componentDegree`
sends a component of line bundles on $Y$ to the degree on $X$.
`componentDegree_classOf` computes the result on a line bundle $L$ as
`Curve.degree` of its pullback. Taking $i$ to be the map from a component
of the normalization gives the corresponding coordinate of
`normalizationMultidegree`.

The construction derives from the Euler difference definition of degree in
`Langlands.Ngo.Hitchin.Curve` and the quotient by families in
`Langlands.Ngo.Hitchin.LineComponents`. On the Picard group of $X$ we choose
a representative. Isomorphism invariance shows that the degree computed on
any invertible module gives the same answer. The unit has degree zero, and
`Langlands.AbelianScheme.integralCurve_degree_tensorObj` proves additivity.

To see constancy for a family on $S\times_k X$, project to $S$. This
projection is proper, flat and locally of finite presentation by base change.
The line bundle is finitely presented and flat over $S$. By
`Scheme.Modules.isLocallyConstant_eulerCharFiber` from
`WeilConjectures.AlgebraicGeometry.Cohomology.DirectImage`, its fibre Euler
characteristic is locally constant, hence constant for connected $S$.
`parameterSquare` identifies restriction at a rational parameter with base
change to $\operatorname{Spec} k$ by cancelling the product square. The
base change formula `eulerCharFiber_pullback_of_isPullback` and the field
formula `eulerCharFiber_eq_eulerChar` identify the value there with the Euler
characteristic of the restricted line. Subtracting the fixed Euler
characteristic of $\mathcal O_X$ preserves equality.

Finally, pulling back a family along $1_S\times i$ commutes with both
restrictions by functoriality of Picard pullback. Thus pullback degree on
$Y$ is constant on each `LineStep` and factors through `lineComponentsLift`.
