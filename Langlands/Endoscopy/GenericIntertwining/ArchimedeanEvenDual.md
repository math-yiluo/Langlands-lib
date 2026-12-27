# Dual Levi assembly for even orthogonal groups

For a flag in dimension $2(m+1)$ whose cuts end at most at $m$, the middle
space has dimension $2(m-c.\mathrm{last}+1)$. `evenAssembly` realizes the
standard Levi parameter of AGIKMS, §1.7, in `ClassicalAdjoint.Parameter`.
The input consists of a continuous matrix homomorphism on each labelled
GL block and a continuous cocycle on the residual even special orthogonal
group over $\mathbb C$. The character `η` selects the component on which to
apply the diagram automorphism. The construction allows both the split and
nonsplit forms. It uses no correspondence for the individual factors.

`evenLevel` uses the widened block levels. The Galois action on the lattice
is the identity in the split case and negates the last axis otherwise.
`evenDualMatrix` applies `leviHom` after reindexing the middle space by
`resEquiv`. Thus the blocks on the far side are contragredients in reversed
coordinates. Continuity and injectivity follow from those of the two maps.
The standard antidiagonal form agrees with `ComplexClassical.evenForm`, so
`evenLeviHom_mem_iff` gives membership in the dual special orthogonal group.

## Restricted weights

A nonzero entry forces equal cut labels. To see what this implies for the
restricted weights, evaluate the defining condition of the split center on
coroots $e_i-e_j$ and $e_i+e_j$. For distinct axes, equal levels give equal
central coordinates, and opposite levels give opposite coordinates. For a
zero level the same conclusion for $i=j$ follows using any other zero level
axis. Such an axis exists unless the residual space is a plane and $i$ is
the last axis. In this exceptional case the two off-diagonal entries between
the opposite weights vanish by `evenSO_plane_apply_of_ne` on the residual
matrix. This proves `evenDualMatrix_blocks` without identifying the two
restricted weights of a split residual plane.

## Action and boundedness

`twistGroup_orthogonal` identifies the diagram action with conjugation by the
middle exchange by evaluating the two matrix products. The identity
`reflection_conj_leviHom` then moves this exchange to the middle block.
`evenComponent_matrix` expresses the resulting equivariance on each component,
so multiplication of block matrices gives the cocycle equation. The same
identity transports twisted conjugation, with ordinary conjugation on the GL
factors. `evenAssembly_eq_iff` recovers each input coordinate by injectivity.
`evenAssembly_bounded` bounds the closure of the image by the continuous image
of the product of the compact coordinate closures.
