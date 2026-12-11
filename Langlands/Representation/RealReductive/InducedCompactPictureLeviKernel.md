# The integrated zero Levi kernel

`ParabolicPair.inducedLeviKernel` applies the integrated inducing representation
to the zero Levi tests from `InducedCompactPictureLeviTest`. A kernel entry at
\((k,k')\) acts on each vector by a Bochner integral of the weighted inducing
orbit. For continuity in operator norm, the operator norm of a difference of two
entries is bounded by the \(L^1\) difference of the corresponding weights times
a bound for the inducing action on their common compact support. Continuity of
the scalar \(L^1\) difference follows by integration on that support.

For a weight obtained by restricting a smooth ambient test, each zero Levi
weight is a test function on the inducing group. The trace predicate for its
regular character supplies a trace-class operator and identifies its trace
with the integral against the character. Equality of the vectorwise integrals
identifies that operator with the kernel entry.
