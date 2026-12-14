# Trace weights on the genuine discrete spectrum

For a family $B$ of subspaces in a complex Hilbert space and a bounded operator
$T$, `kpDiscreteTraceWeight B T X` is the operator trace of the compression
$P_X T|_X$ when $X$ is closed and belongs to $B$, and zero otherwise.
The extension to all subspaces allows one to sum over the indexing set used
for the covering spectrum in the invariant trace comparison.

Suppose $B$ is a pairwise orthogonal family of irreducible subrepresentations
of the KP right action whose closed span is the discrete part. If $T$ is trace
class with range in the discrete part, `hasSum_kpDiscreteTraceWeight` gives
an unconditionally convergent sum of these weights equal to the trace of $T$.
The proof adjoins the orthogonal complement of the closed span to the family,
applies `hilbertSum_trace_hasSum`, and removes the added summand because the
range hypothesis makes its compression zero. Extending by zero preserves the sum.

If the range is also genuine for the prescribed central character,
`kpDiscreteTraceWeight_support` shows that every nonzero weight belongs to a
genuine irreducible in $B$. Indeed the genuine subspace is closed by continuity
and invariant by centrality. Orthogonal projection to an irreducible commutes
with the unitary action, so it takes genuine vectors into the intersection of
the irreducible and the genuine subspace. By irreducibility this intersection
vanishes unless the irreducible is genuine. In the vanishing case the compression
is zero. This argument uses neither a multiplicity formula nor an assumption
that $T$ preserves individual summands.
