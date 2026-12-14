# Trace moments of local Hecke scalars

For an invariant summand of the adelic Hilbert space, `compressionWeight`
is the trace of the compression of the integrated action of a fixed test
composed on the right with a bounded operator $B$. The same definition covers
the identity and a twisting operator. The summand need only be invariant
under the group action.

`hasSum_traceMoments` starts with a restricted test at a finite set $S$ and
extends it by factors at a disjoint finite set $T$. Suppose the new local
operators on summand $i$ are $a_{i,p}$ times level averaging, and the levels
have volume one outside $S$. For integrable tests as in the theorem, if the
extended operator composed with $B$ is trace class, its trace is the sum over
$i$ of the original compression weights multiplied by
$\prod_{p\in T}a_{i,p}$.

## Origin and proof

This combines `hilbertSum_trace_hasSum` with
`operatorTrace_summandCompression_restrictedTest`. Replacing the added
factors by normalized indicators recovers the original test by the volume
condition and `restrictedTest_eq_sdiff`. The compression identity then
extracts the finite product from each trace in the Hilbert sum.
