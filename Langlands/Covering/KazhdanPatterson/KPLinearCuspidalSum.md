# The linear cuspidal Hilbert sum indexed by realizations

`KPLinearIndex K r` consists of the cuspidal operator realizations in rank $r+1$ trivial on the positive split centre. `kpLinearIndex_injective` proves that sending such a realization to its positive-rank class is injective. Equality of classes gives equivalence of the operator realizations, and `cuspidalOperatorMultiplicityOne` gives equality of the underlying spaces of forms.

## The decomposition

`kpLinearClosure_hilbertSum` identifies the canonical almost-everywhere cuspidal subspace with the internal Hilbert sum of the closures of the form classes of all these realizations. Each closure is viewed inside the cuspidal subspace by taking the inverse image under its inclusion.

The proof starts in the positive quotient model for the canonical split component. `groupSchemeFullAEL2CuspidalDecomposition` applied to the compactness theorem for the general linear group gives a Hilbert sum of irreducible closed invariant subspaces there. For each summand, `generalLinearCuspidalSummandRealization` supplies a cuspidal operator realization and a class map with dense image in the summand. Its forms descend to that quotient and so the split centre acts trivially.

The canonical isometry takes the positive quotient cuspidal space onto the canonical cuspidal space. The image of each summand in the ambient canonical $L^2$ space is precisely the closure of the corresponding realization. Indeed, the composite class map takes each form to its canonical class, and the isometric embedding has closed image and commutes with taking closures. This proves injectivity of the assignment from summands to realizations.

For surjectivity, a given realization has positive descent and hence a corresponding irreducible closed invariant subspace by `generalLinearCuspidalRealizationSummand`. The Hilbert sum version of Schur's lemma gives a unitary equivalence with a member of the decomposition. `generalLinearCuspidalSummandEquivalence` transfers the equivalence to the operator realizations. Operator multiplicity one identifies them. Reindexing by the resulting bijection preserves orthogonality and dense span, and transport by the canonical isometry proves the result.

## Compression traces

For a bounded ambient operator $B$, `kpLinearCompression` is its compression to a single such closure. If the compression to the full cuspidal subspace is trace class, `kpLinearCompression_hasSum` shows that each single compression is trace class and their traces sum unconditionally to the trace on the cuspidal subspace. This applies `hilbertSum_trace_hasSum_comap` with the inclusion of the cuspidal subspace. No invariance of $B$ is required. The result does not identify a particular test operator or restrict the sum to a norm label.
