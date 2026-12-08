# Relative cohomology traces with a trivial multiplicity factor

An intertwining coefficient map that induces a bijection on relative
cohomology conjugates the induced endomorphisms in each degree.
`trace_cohomologyMap_eq_of_intertwines` gives the resulting equality of
linear traces.

On \((V \otimes M) \otimes E\), let \(M\) be finite-dimensional with
trivial compact and Lie actions, and let the endomorphism act on \(M\).
Suppose that \(H^i(V \otimes E)\) is finite-dimensional in the degree under
consideration.
Swapping the last two factors intertwines the compact and Lie actions
and carries the endomorphism to \((V \otimes E) \otimes M\).
`trace_cohomologyMap_trivialMiddleTensor` uses the cohomology isomorphism
for this tensor interchange and the trace formula for a final trivial
tensor factor. The trace is the dimension of \(H^i(V \otimes E)\) times
the trace on \(M\).

`trace_tensorCohomology_of_multiplicity_comparison` applies this identity
under the same two finiteness hypotheses. The coefficient map into the
tensor model induces a bijection on degree-\(i\) cohomology after tensoring
with \(E\). It intertwines the specified endomorphisms, with the
endomorphism on the tensor model acting through \(M\).
