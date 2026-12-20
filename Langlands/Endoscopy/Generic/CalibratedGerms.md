# Classical normalization of the comparison of germs

`CalibratedGermsStatement` is a sufficient criterion derived from the
regular coefficient calculation in AGIKMS, Appendix D.3–D.5, pp. 183–195.
It relates a splitting-normalized calculation on a single row of rational
classes to the Whittaker normalization of the germ comparison.

Work over a finite extension of \(\mathbb Q_p\) with an additive character
\(\psi\) and its self-dual Haar measure. Take germ models \(A,B\) for the
two character families. Use the orbit fibers, Whittaker lattices and
multiplicity bounds of `GermGeometryStatement`. Also assume its coset
volumes and Fourier integrals, common codimension, compatibility of the
charts with group matching and contraction conditions on \(c\).

The form of \(A\) and the two summands of the form of \(B\) must come
from `ClassicalTriple`, with the latter decomposition witnessed by a
linear equivalence. Use the corresponding three actions on complex
vector spaces given by `TorusAction`. The epsilon factor \(\epsilon\)
of the Whittaker transfer factors must be the quotient of their
`spectralTate` values, with the source in the numerator.

Let \(X,Z\) be the rows defining Lie matching. At the chosen index
\(q_0\), assume the weights of \(X\) are residual weights times the
specified Whittaker transfer factors. Replacing these factors by their
splitting versions must give regular slices of weights \(\Lambda\),
with \(\Lambda(a_0)=1\). The regular slices of \(Z(q_0)\) have weight
one. Each space has a `GermBracket`, an alternating bilinear bracket
satisfying Jacobi, using the given additive and scalar operations.
For every sufficiently large \(n\) require a common index \(q\) giving
`SquareShift` by \(c^n\) from \(q_0\) on both sides. This condition
includes the quotient measures, adjoint ranks and discriminant factors.

Then all regular measures of both models are invariant orbital measures.
There is a `GermComparison` with models \(A,B\), selected orbit \(a_0\),
dilations \(c^{2n}\), Lie relation `LieMatches X Z` and weights
\(\Delta(a)=\epsilon\Lambda(a)\). Its Fourier transfer factor times
\(\Delta(a_0)\) is one. The criterion leaves the geometric hypotheses,
including the splitting slices and the square shifts, to be verified
for any application.
