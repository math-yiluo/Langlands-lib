# Point evaluation on the weighted Harris ball

Let \(F\) be a finite-dimensional complex inner-product space and
\(\tau\) a Levi action. Assume that the section weight \(W\) satisfies
`W.toFun z = τ.toFun (ballLeviTrivialization z)` for every affine coordinate
\(z\). The bounded map `ballEvaluateAt` at an interior point \(z\) applies
the isometric induced action of the reflection through the section at
\(z\), then evaluates at the origin.

When \(F\) is nonzero and \(\tau\) is regular and irreducible on the
origin stabilizer, `ballEvaluateOrigin_induced_polynomial` evaluates a
translated polynomial using its representative in the uniform polynomial
closure. The Levi factor of the reflection at \(z\) is the trivialization
matrix defining \(W(z)\). This yields the weighted value \(W(z)f(z)\)
for vector polynomials \(f\), and continuity extends the formula to
their uniform closure.

For a vector in the weighted polynomial closure in \(L^2\),
`ballPointValues_ae_eq` identifies the function of interior evaluations,
extended by zero off the ball, with the vector's \(L^2\) representative
almost everywhere. An approximating sequence of weighted polynomials
converges at each interior evaluation because that evaluation is bounded.
A subsequence converges almost everywhere by convergence in measure,
so both limits agree almost everywhere.

`norm_ballEvaluateOrigin_induced` compares evaluation at the origin
after a form-preserving matrix acts with evaluation at the inverse image
of the origin. On polynomials the two vectors are related by the compact
cocycle and the origin weight. Both of these coefficient operators are
isometries. Continuity extends the operator identity to the \(L^2\)
closure and gives the equality of norms there.
