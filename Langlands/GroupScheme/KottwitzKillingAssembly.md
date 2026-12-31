# Finite sums of Killing form comparisons

`Langlands.GroupScheme.kottwitzKillingAssembly` proves `KottwitzKillingAssemblyStatement`. The proof separates addition of indices from orthogonality in the ambient Lie algebra. This is the combination step for individual comparisons such as `KottwitzKillingDivisionStatement`.

## Adding the indices

`KottwitzHilbert.TraceDecomposition.pi` takes decompositions for functions on pairs of spaces $X_t,Y_t$ and gives one for the sums of the functions on the dependent products. Its index is the sum of the indices. The functions can be arbitrary. The proof uses `Fintype.induction_empty_option`.

* An equivalence of index sets gives two linear reindexings of products. Apply `TraceDecomposition.change` and reindex all three sums.
* Over the empty set the product spaces are subsingletons. Transport `TraceDecomposition.same` for the constant zero function by the linear equivalence between these spaces.
* Over an option type, split off the value at `none` by `LinearEquiv.piOptionEquivProd`. Apply `TraceDecomposition.sum` to that factor and the induction hypothesis for the remaining factors, then transport back.

## Eliminating the mixed terms

If $z$ centralizes an image, invariance gives
$$
B([i(u),i(w)],z)=B(i(u),[i(w),z])=0
$$
for the Killing form $B$. Linearity extends this to the bracket span by `Submodule.span_induction`. This is `killing_eq_zero_of_mem_bracket_span` in `KottwitzHilbert`. The bracket-span hypotheses for the trace-zero examples follow from the lemmas in `TraceZeroBracketSpan` when the maps preserve commutators.

In `killing_sum_eq` apply this vanishing to each indexed term against the centralizing vector, using symmetry also in the opposite order. In the remaining double sum every inner sum reduces to its diagonal term by the same vanishing against each distinct indexed image. This argument applies on each side independently.

Finally the hypothesis on $Z$ gives the same diagonal function on both sides. Add its index-zero decomposition to the product decomposition and rewrite by the two diagonal expansions. This proves the comparison on the parameter spaces themselves.
