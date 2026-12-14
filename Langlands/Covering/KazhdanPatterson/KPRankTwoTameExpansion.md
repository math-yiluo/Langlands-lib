# Mixed moments on the genuine discrete spectrum

`KPTraceCoverData.TameDiscreteExpansion` describes a family of complex weights
on a common index space, a family of trace values for words, and a condition
on each local parameter pair. The index set used for the expansion is exactly
the union of the supports of the weights over the allowed tests. A single
system of Hermitian pairs on this set satisfies the local condition and has
sums bounded in norm at each place uniformly in the index. Each allowed test
has summable weights and a `HasSum` formula for every mixed word.

`KPTraceCoverData.exists_tameDiscreteExpansion` proves this property on the
rank-two twist-zero cover assuming `KPRankTwoTamePowerActionStatement`.
Fix an orthogonal family of irreducible summands spanning the discrete part
after closure, a finite set with tame complement, and Haar measures on the
outside covers. The tests are trace-class operators on the quotient whose
ranges are discrete, genuine and fixed by every outside lifted level. Weights
are compression traces `kpDiscreteTraceWeight`. Word traces are traces of the
operators `kpDiscreteWordOperator` composed with the test on the right, with
`tameLetters` and `tameScale` implementing the mixed word. The uniformizers
and the residue cardinalities both come from `LocalFieldData.ofInstances` on
the absolute value completions.

For each index in the union, choose a test with nonzero weight. By
`kpDiscreteTraceWeight_support` this index is a genuine discrete summand of
the given family. By `kpDiscreteTraceWeight_fixed` it has a nonzero common
fixed vector. Apply `exists_tameOutside` at each outside place to obtain a
pair realized by `KPOutsidePrincipalEmbedding` with the required scalar
equalities. The first scalar bound in `tameWordTrace` bounds the norm of the
sum by the $L^1$ norm of the first test divided by the square root of the
residue cardinality. This bound is independent of the chosen summand and
trace-class operator. The parameter recovered by `tameParameter` also uses
only the summand and local data, so `hasSum_tameWords` applies to the same
pairs for every test. Apply it to the expansion in `tameWordTrace` and then
take the empty word to obtain summability of the weights.

This is the discrete contribution for the specified operators. Comparison of
their traces with the linear side and the continuous terms requires separate
arguments.
