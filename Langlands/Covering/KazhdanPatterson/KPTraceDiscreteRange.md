# Discrete spectrum in the image of a compact integrated action

`CommutesWithInvariantProjections` means that an operator commutes with the
orthogonal projection onto each closed invariant subspace of a representation.
For a norm-preserving representation, a compact operator $T$ with this property
has image in the discrete part. This gives a criterion for the discrete support
needed by the automorphic trace expansion.

The proof uses the compact self-adjoint spectral theorem on $S=T^*T$.
The zero eigenspace is killed by $T$. For a nonzero eigenvalue, its eigenspace
$F$ is finite-dimensional. Every invariant projection commutes with $T^*$ by
taking adjoints, hence with $S$. For $v\in F$ all such projections send $Tv$
into $T(F)$. Thus `mem_discretePart_of_starProjection_mem` puts $Tv$ in the
discrete part. The inverse image of that closed subspace under $T$ is closed
and contains the dense span of all the eigenspaces, proving the assertion.

An operator given on vectors by integrating scalar multiples of group actions
commutes with these projections. Indeed `starProjection_map_of_invariant` gives
commutation for each action. Reflection in the invariant subspace commutes too,
and is a continuous linear equivalence, so it passes through the Bochner integral.
Expanding the reflection as twice the projection minus the identity gives the
claim.

`kpSplitCentreQuotientAction.discrete_range` takes representatives in the
original covering group for each element of the split quotient. The quotient
action agrees pointwise with the action of these representatives. A trace-class
operator factors as a product of Hilbert–Schmidt operators and is therefore
compact by `hilbertSchmidtCompact`. The criterion applies to the original
right regular representation, as required for `discretePart` on the cover.
