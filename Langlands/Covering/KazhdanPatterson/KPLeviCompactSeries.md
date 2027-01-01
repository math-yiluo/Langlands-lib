# Summing proper discrete Levi contributions

`compactWordSeries` is the sum over labels $i$ of

\[
  a_i\,\operatorname{tr}(B_i A_i(k_l)),
\]

where $A_i$ is integration in an adelic unitary representation, $B_i$ is
bounded, and $k_l$ is the compact kernel obtained by inserting a tame word $l$
into $k$. The weights $a_i$ are complex and independent of the word. The
index type need not be finite or countable.

`compactWordSeries_expansion` proves summability for every word and a
`KPBlockWordExpansion` for the genuine block system. It assumes rank greater
than one, Mezo's first assumption, compactness of the adele quotient, the
continuous identifications of finite completions with continuous inverses,
uniform levels outside the finite set, and uniformizers at those places.
The compact test has a genuine unit tail in the sense of `HasGenuineUnitTail`.
Each representation has a dense realization by induced sections. The operators
$B_i A_i(k)$ are trace class and the coefficients
$q_i=a_i\operatorname{tr}(B_i A_i(k))$ are summable. Only labels with
$q_i\ne 0$ require a discrete proper inducing family.

The single-family identity `compactWordOperator_trace` gives the product of
$q_i$ and the Hecke scalars. On the support of $q_i$, the base operator has
nonzero range. The scalar action there bounds each letter by the operator
norm, hence by `letterMass` independently of the label. The proper block
description follows from `IsDiscreteProper.leviParameter`. The auxiliary
lemma `KPBlockWordExpansion.of_summable` propagates absolute convergence by
induction on the word. At each step the preceding absolute summand times the
new letter bound is a summable majorant. The resulting sums give the values
of the trace series with the same coefficients and parameters for all words.

`compactWordSeries_of_compression` obtains the two base trace hypotheses when
the spaces are pairwise orthogonal closed subspaces and
$B_i A_i(k) = T_i S_{ii}$, where $S_{ii}$ is the compression of one trace-class
operator and $|a_i|\,\|T_i\|$ is uniformly bounded. Indeed,
`KPTraceSummable.compression_bounds` supplies summable bounds for the trace
pairings of the compressions. The trace ideal property and domination by a
constant times those bounds give the two assertions. No exhaustion of the
ambient Hilbert space by the subspaces is needed.
