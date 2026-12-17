# Compact averages of translated cuspidal coefficients

Let $S$ be a cuspidal operator realization of positive rank over a number field, with compact additive adelic quotient. `translatedCoefficientSpan` is the algebraic span of the functions $g\mapsto v(gy)$ for realized coefficients $v$ and arbitrary adelic matrices $y$. These functions are continuous. For a compact open subgroup $L$ at finite places and a continuous weight $w$ on the standard infinite compact $K$, `levelCompactAverage` sends $f$ to

$$g\longmapsto \int_{L\times K} w(k) f(g l k)\,dl\,dk,$$

using probability Haar measures and the natural adelic embeddings. This average is designed to test one coordinate of a Levi coefficient when the translating matrix varies.

`levelCompactAverage_mem` assumes triviality on the split centre and a finite-dimensional left translation orbit span for $w$. It shows that averaging the translated span gives functions in the image of `OperatorRealization.coefficientEvaluation` for $S$.

For one generator, split $y$ into its infinite and finite components and absorb the finite component into the realized vector. Fubini's theorem and `exists_adelicTranslateSpan` identify the inner integral over $K$ with a realized coefficient evaluated at $g l$. The finite adelic representation is smooth, so the orbit map on $L$ is locally constant and has finite image by compactness. The integral over $L$ stays in the span of that finite set by `Langlands.Archimedean.InductionStages.integral_mem`. Linearity extends the result to the whole translated span. Continuity on the product of compact groups supplies the required integrability.
