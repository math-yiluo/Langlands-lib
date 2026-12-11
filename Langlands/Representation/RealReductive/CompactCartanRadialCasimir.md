# The radial Casimir on a compact Cartan

`compactCartanCasimir` is the quadratic element obtained from the restricted trace form on the complex Cartan. In a root basis, the vectors of weight zero and their trace-dual vectors lie in the complex Cartan. The weight-zero vectors form a basis there, and the restricted trace form pairs them with their original duals. This identifies the quadratic part of the radial representative.

At a regular Cartan element, the adjoint eigenvalue on the root space of `α` is its root character value `t`. The radial trace identity replaces the root term by `t/(t−1)` times the bracket of the basis vector with its trace dual. That bracket is the trace dual of the complex-linear extension of `α`. The eigenvalue for `−α` is `t⁻¹`, and its trace-dual vector is the negative of that of `α`. Pairing the two terms gives `(t+1)/(t−1)` times the trace dual of `α` for each positive root.

`envelopingTestAction_traceCasimir_eq_compactCartanRadialCasimir` gives this formula for the value of the trace-Casimir derivative on a locally conjugation-invariant test. Regularity makes each displayed root denominator nonzero.
