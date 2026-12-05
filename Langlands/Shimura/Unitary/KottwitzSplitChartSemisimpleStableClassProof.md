# Stable conjugacy at semisimple elements of a split chart

`Langlands.Shimura.KottwitzLocal.splitChartSemisimpleStableClass` proves
`SplitChartSemisimpleStableClassStatement`. In its split unramified chart, if
two local points `x` and `y` are stably conjugate to a semisimple point `gamma`,
they are conjugate by a local point. Here stable conjugacy is conjugacy after
mapping the local points to `GeometricPoints σ p` over `ℚ̄_p`.
[Statement](KottwitzSplitChartSingularParts.md)

## Proof

Choose geometric conjugators `a` and `b` with `a⁻¹ x a = gamma` and
`b⁻¹ y b = gamma` in geometric points. Their composite `g = a b⁻¹` satisfies
`g⁻¹ x g = y` there.

For each upper place `q` of `K` above `p`, choose a complex embedding `i` of `K`
inducing `q` via `KottwitzDual.harrisPlace_surjective`. The geometric chart gives
a field embedding `K_q → ℚ̄_p` at `i`. Evaluating its matrix coordinates at `i`
sends the geometric conjugator to an invertible matrix and the geometric base
points to the scalar extensions of `x_q` and `y_q`
(`pointMatrices_baseGeometricPoints`). Thus the geometric intertwining
equality descends to `x_q z_q = z_q y_q` for some `z_q` in `GL_n(K_q)` by
`Langlands.LinearAlgebra.exists_units_intertwiner_of_map`. The field `K_q` is
infinite because it contains the number field `K`.
[Matrix conjugacy descent](../../LinearAlgebra/MatrixConjugacyDescent.md)

The split group is identified by `basePointsEquiv` with
`(∏_{q upper} GL_n(K_q)) × ℚ_pˣ`. Take the local conjugator `h` corresponding to
`((z_q)_q, 1)`. To show `h⁻¹ x h = y`, equivalently `x h = h y`, compare the
two coordinates of the product. The upper components agree by the
intertwining equalities. The multipliers agree by
`multiplier_eq_of_isStablyConjugate`, since `x` and `y` are geometrically
conjugate. Injectivity of `basePointsEquiv` gives the required equality.
[Split group coordinates](KottwitzSplitChartPoints.md)

## Mathematical context

The placewise descent works with arbitrary square matrices, so the proof
applies to stable classes throughout the split group. The theorem retains the
semisimplicity hypothesis of the published statement. The role of semisimple
stable orbital comparisons in the Shimura-variety setting is discussed in
Kottwitz, *On the lambda-adic representations associated to some simple
Shimura varieties*, Invent. Math. 108 (1992), §5, pp. 662–663
(`kottwitz-1992-lambda-adic-simple-shimura`).
