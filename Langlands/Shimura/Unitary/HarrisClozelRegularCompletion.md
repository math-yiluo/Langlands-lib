# Regularity in a central simple completion chart

`HarrisClozel.IsRegularCompletionUnit K A x` means that the reduced characteristic polynomial of the unit $x$ of a finite dimensional central simple $K$-algebra $A$ is separable. The fields and algebras here lie in `Type`. The condition agrees by definition with `JacquetLanglands.IsRegular` in a division algebra. At a split completion one can thus use a matrix algebra in the chart and impose regular semisimplicity without requiring local ellipticity.

## Origin and proof

These are algebraic extensions of the localization argument in `Langlands.TraceFormula.DivisionRationalOrbitSupport` and the conjugation argument in `Langlands.TraceFormula.DivisionAlgebraRationalConjugacy`. Both arguments use splitting fields and apply to central simple algebras.

* `reducedCharpoly_algEquiv` transports the reduced polynomial across an algebra equivalence. After extension to a splitting field of the target, compose the scalar extension of the equivalence with the target splitting chart. The two polynomials map to the characteristic polynomial of the same matrix by `reducedCharpoly_map_chart_fintype`. Injectivity of polynomial scalar extension gives equality.
* `reducedCharpoly_completionChart` applies this transport to a chart $K\otimes_F A \simeq \Delta$ and uses `reducedCharpoly_baseChange`. For any $a\in A$, the polynomial of the image of $1\otimes a$ is the image of the polynomial of $a$ under $F\to K$.
* `reducedCharpoly_completionUnit_conj` maps the conjugation $z^{-1}xz$ to a matrix conjugation in a splitting chart and applies `Matrix.charpoly_units_conj'`. Polynomial injectivity descends the equality. Rewriting the separability condition gives `IsRegularCompletionUnit.conjugate`.
