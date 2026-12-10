# Pointwise limits of derivatives

Let \(f_n\colon\mathbb R\to E\) be continuously differentiable maps into a real
Banach space. Suppose \(f_n\) converges pointwise to a continuously
differentiable map \(g\) and \(f_n'\) converges pointwise to a continuous map \(h\).
Then \(g'=h\).

For each natural number \(k\), the points where all derivative norms are at
most \(k\) form a closed set. These sets cover the line by pointwise
convergence of the derivatives. Baire's theorem gives a dense union of their
interiors. On a small interval in any such interior, dominated convergence
passes the fundamental theorem of calculus for \(f_n\) to \(g\) and \(h\).
Differentiating that integral identity gives \(g'=h\) there. Continuity of both
functions extends the equality to every point.

The lemma can be applied along a smooth real curve when coefficient extraction
gives two pointwise limits and the regularity of the limiting coefficients is
known independently.
