# Stable classes in an invariant exponential chart

`Langlands.Endoscopy.Transfer.Exponential.StableChartStatement` relates the
geometric classes in `Exponential.Row` to the exponential chart results in
`Langlands.Endoscopy.Tempered`. Let $G$ be affine and locally of finite type
over a characteristic-zero nonarchimedean local field $F$.

The rational Lie vectors conjugate to $x$ over an algebraic closure and those
conjugate over a separable closure form the same set. Likewise ordinary
`geometricConjugate` agrees with membership in `ChartRows.groupClass`.
These identifications use the isomorphism of closures in characteristic zero
and the comparison between base-changed rational points and affine points.
Inverting the conjugator converts the right action to the left action.

Let $L:U\to V$ be any `Chart`, which in particular has trivial twist. The
statement gives three separate implications.

* `Tempered.GeometricChartStatement` implies that two members of $U$ are
  geometrically conjugate exactly when their exponentials are.
* If $G$ is connected reductive, `Tempered.StableDiscriminantStatement`
  implies equality of the Lie discriminant factors of two members of $U$
  whose exponentials are geometrically conjugate. Both factors compare to the
  group factor at the second exponential.
* If $G$ is connected reductive, `Tempered.SmallStableStatement` gives a
  neighborhood of zero in $U$ with the following property. For $x$ there,
  suppose every rational member of its geometric Lie class is regular in the
  sense of `LieKernel.Regular`. Then the entire rational Lie class lies in
  $U$ and the entire rational geometric class of $L(x)$ lies in $V$.

The last implication uses invariance of the chart. Once some rational
conjugate of a point belongs to the chart, so does the original point.
The neighborhood is independent of any choice of representatives or tests.
