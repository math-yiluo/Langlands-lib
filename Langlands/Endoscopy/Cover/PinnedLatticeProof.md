# Lifting the simple coroot basis

`pinnedLattice` proves `PinnedLatticeStatement` for the maximal torus
specified by the pinning. Write $f$ for its map from the cocharacters
of the simply connected preimage torus. `Choice.corootMap_injective`
gives injectivity, and `Choice.corootImage_eq_corootSpan` identifies
the image with the coroot span. The projection to the algebraic
fundamental group is `Rigid.pinnedProjection`. Its surjectivity and
kernel formula give exactness.

The simple coroots are linearly independent and span this same
submodule over $\mathbb Z$. In `lift_basis` we transport their basis
of the span to the range of $f$ and then along the inverse of the
linear equivalence from the source to the range. Injectivity of $f$
gives uniqueness on each basis vector.

For each Galois element $\sigma$, `IsRationalSplitting.coroot_mem`
applied to $\sigma^{-1}$ gives the image of each simple coroot under
$\sigma$. Equivariance and injectivity of $f$ give the same permutation
on the lifted basis. In `perm_of_basis` the representation laws and
injectivity of the basis give the identity and composition laws on the
indices, hence also the inverse permutations and uniqueness. Both
torus actions are locally constant. Equality of two operators on the
preimage lattice forces equality of the induced permutations, proving
local constancy of the latter.
