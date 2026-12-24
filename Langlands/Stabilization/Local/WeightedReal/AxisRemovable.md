# Removal of real root hyperplane poles on the unitary axis

`AxisRemovableStatement` gives a sufficient condition for the analyticity
of the normalized intertwining operators on a finite compact type used in
`ContinuedWeightStatement`. This is the analytic input to Arthur,
*Canonical normalization of weighted characters and a transfer conjecture*
(1998), Proposition 2.3, p. 8. The criterion is derived from the Library's
`ImaginaryHyperplaneDivision` and `RootHyperplanePoles`. It applies in
particular to a family of unitary maps on the regular imaginary parameters,
whose operator norms are at most one.

Write \(j(x)=ix\) in coordinates on \(\mathbb C^n\). Let \(D\) be open
dense with \(j^{-1}(D)\) dense in \(\mathbb R^n\). Take a function \(F\)
into a finite-dimensional complex normed space, weakly holomorphic on \(D\).
Assume that every continuous linear functional applied to \(F\) satisfies
`HasRootHyperplanePoles` on \(D\) for a collection of complex linear forms
\(l_k\) that are real and nonzero on the real subspace in the sense that
each restricts to a nonzero real linear form. In particular, at any point
\(s_0\), a power of a finite product of \(l_k(s-s_0)\) clears the poles
of the scalar function locally. Assume \(\|F(j(x))\|\le C\) for every
\(j(x)\in D\).

`axisExtension` takes the limit through \(D\). It agrees with \(F\) on
\(D\) and is complex analytic at all points of \(D\cup i\mathbb R^n\).
At every such point the asserted limit exists in norm. Its restriction
along \(j\) is real analytic and satisfies the same bound everywhere.
The hypothesis on the possible polar hyperplanes is essential to the
argument, since the bound alone controls values on a real subspace.
