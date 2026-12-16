# Spectral replacement for quotient traces

`KPArchRadial.HasOperatorMoments` relates two descriptions of one array of
complex numbers. The entries are traces in `kpTraceOperatorTrace` on the
full quotient, and they satisfy `HasSpectralMoments` on a specified Hilbert
space with local functions $L_i$. The Hilbert space can be a closed subspace
of the space on which the full traces are taken.

`trace_on_range` uses the orthogonal compression formula for trace-class
operators. If the range is contained in a closed subspace $V$, the diagonal
block on its orthogonal complement vanishes. Hence the compression to $V$
has the original trace. `trace_on_subspace` transfers a quotient trace to the
scalar computed from an operator on $V$ that agrees with the full operator
there.

`ProductAssembly.operatorMoments` assumes a common right level for the
compactly supported finite tests, the integral formulas for global operators
with archimedean indices $2j+1$, and the identification of their traces with
quotient traces. It requires trace class of the smoothing operator at index
one for each compact open level and a factorization of the traces on the
invariant Hilbert summands. It chooses a common level, forms the corresponding
Hecke tests and applies `ProductAssembly.integralMoments`.

Given two such arrays, `HasOperatorMoments.compare` uses
`HasSpectralMoments.compare_mul` and finite trace replacement. Suppose that
for every member of the comparison set and at every moment, the two quotient
traces are related by the same scalar $d$. The result supplies quotient
traces for the replacement member at moment zero with the same relation.
No uniqueness argument for compatible quotient measures is required because
the comparison hypothesis applies to every pair of realized traces.
