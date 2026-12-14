# The lift identity from a normalized comparison on regular tests

`KPCharacterLiftOfTraceStatement` is a sufficient criterion for
`IsKPCharacterLift` over a characteristic-zero nonarchimedean local field
containing the indicated primitive root. The rank and degree are positive.
It assumes the Hilbert pairing or its inverse and the prescribed torus formula
for the twisted cocycle, with a local splitting defining the covering topology.

Given a Haar measure on the linear center and a Haar measure on the cover,
there exist Haar measures on the linear group and the covering center with
the following property. Take a faithful coefficient character, a linear
central character with open kernel, and irreducible admissible representations
$\tilde\pi,\pi$ of the cover and the linear group, with $\tilde\pi$ genuine
for that coefficient character. Suppose for all pairs satisfying
`AreKPCentralAverageMatching` with the covering test supported over regular
semisimple elements of determinant in $F^{\times n}$ that
$$
\operatorname{tr}\tilde\pi(\tilde f)
= |n|_F^r K^{-1}\operatorname{tr}\pi(f),
\qquad K=\texttt{kpCharacterLiftConstant}(F,r,n,c).
$$
Then the two representations satisfy the character lift relation. The
criterion assumes this scalar comparison for the given representations.

`kpCharacterLiftOfTrace` chooses the measures using `kpLocalSheetMeasure`
and `kpRegularStarPullbackTest`. For $x^n$ regular semisimple, each root is
regular semisimple and `ordinaryRegularSemisimpleCharacterValues_charZero`
gives the linear character values. Apply the comparison to the matching
pullback tests, and use `kpRegularStarLocalValue` for the value at $x^*$.
Haar uniqueness and `distribution_smul_measure` show that the same value
works for every covering Haar measure. The factor $|n|_F^r$ cancels the
power-map contribution, and multiplying by the nonzero Weyl factor at $x^n$
gives precisely the normalization in `IsKPCharacterLift`.
