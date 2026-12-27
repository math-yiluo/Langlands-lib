# Matrix traces of integrated level tests

Arthur, *A stable trace formula I*, §§1–3, pp. 13–15, 24–26 and
38–39, describes the central test functions and their spectral
evaluation. For the ordinary terms of (3.11)–(3.12), pp. 45–46, one
can ask when the integrals against these evaluations determine a
coefficient. This question arises in passing between the distribution
and coefficient comparisons of §10, pp. 144–146, Proposition 10.7.
The finite-dimensional criterion here is an auxiliary derivation.

## Restricting the action

For a family of actions linear in the test, `MatrixCompression`
specifies a linear space of tests and a finite-dimensional subspace
$V_\pi$ of each representation space containing the ranges of all
these tests. Each product and adjoint must be represented by one test
simultaneously at all labels. The subspaces can have dimension zero.

`restrict` restricts both domain and codomain to $V_\pi$. Products
are preserved since each intermediate vector lies in $V_\pi$.
`matrices` expresses the restrictions in orthonormal bases.
The coordinate isomorphism preserves kernels and surjectivity.
In positive dimension a surjective restriction realizes the identity
matrix, whose trace is nonzero.

To prove `operator_trace`, factor the action as $i q$, where $i$ is
the inclusion and $q$ has codomain $V_\pi$. Finite-dimensional
cyclicity gives trace class and identifies the operator trace with
that of $q i$. Its diagonal sum is exactly `matrix_trace`. Taking
adjoints therefore conjugates the trace. The same diagonal sum and
Cauchy–Schwarz bound its absolute value by $N r$ if the dimension is
at most $N$ and every unit vector has image of norm at most $r$.

## Specialization to the ordinary trace

`LevelCompression` takes the actions to be `CentralDatum.Level.action`
on the prescribed unitary classes. `ordinary` uses `Traceable` to
identify the resulting trace with the level character. For `bound`,
choose a single compact lift $g$ of the projected test using the given
central measure and character. The integrated action uses the domain
measure from the same `Measures` data. Unitarity and the integral norm
inequality give $r=\int |g(y)|\,dy$ independently of the class.

`localData` deduces the hypotheses of `MatrixTests.LocalData` from
surjectivity and distinct kernels on the positive-dimensional part
of a given set, measurable ordinary traces continuous after pullback,
and an almost everywhere dimension bound. It does not construct the
compression spaces or establish those representation-theoretic and
measure-theoretic hypotheses.
