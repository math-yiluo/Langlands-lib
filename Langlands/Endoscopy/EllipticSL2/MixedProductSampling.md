# Sampling mixed orbital expansions

`Mixed.TraceSupport U V b p` bounds the support of the regular mass `b`
after pushforward by `halfTrace` by a finite set `U` in the number field.
For each central label `j` and real orbit sign pattern `e`, the support of
the pushforward of `p j e` by `finiteTrace` must lie in the finite set `V`
of tuples of local traces. This allows cancellation over a trace fibre.

Fix the selected real and finite places, the nonsquare local parameters,
the window `W`, the finite normalizations `N`, the real parameters and
measures, and the singular tuples `z` with zero imaginary parts and their
measures `A`. Write `I` for the finite real index set and `J` for the
finite index set of singular tuples. `Mixed.exists_samples` gives pure
source tests `Y i` indexed by `Fin n`, with

\[
  n \le |U| + |J|\,2^{|I|}\,|V|.
\]

For every pure source test `y` there are coefficients `L y` such that
every `orbitalExpansion` satisfying `TraceSupport` takes at `y` the
corresponding linear combination of its values at `Y i`. Both the tests
and the coefficients are independent of `b` and `p`. The bound is an upper
bound, allowing empty supports and linear dependencies. The window can be
arbitrary and the singular tuples need not be distinct.

The proof derives the finite family from the factorization through traces
in `MixedProductDetection` and `MixedProductTrace`. `traceEntry` indexes
the regular evaluation at a half-trace and the product of a finite trace
evaluation with a signed real orbital integral. The trace evaluations are
extended by zero off the respective ranges. `orbitalExpansion_mem` pushes
each mass forward and writes its contribution as a linear combination of
these entries using `Finsupp.linearCombination_mapDomain`.

The linear algebra lemma `sample_span` uses
`Submodule.exists_fun_fin_finrank_span_eq` to choose a basis from the
evaluation vectors of a finite list of functions. Choose a preimage test
for each basis vector and expand every evaluation vector in that basis.
Induction on the span of the functions proves the interpolation formula.
Counting the indices of `traceEntry` gives the displayed bound. The choice
of a basis is nonconstructive.
