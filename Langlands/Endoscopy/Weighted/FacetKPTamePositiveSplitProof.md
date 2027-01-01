# Positive-depth Lie comparison over a tame splitting field

`kpLieTameDescentPositiveDepthSplit` proves
`KPLieTameDescentPositiveDepthSplitStatement` by applying
`kpLieTameDescentPositiveDepthSplit_of_liftedGroups` to `tameLiftedGroupsSplit`.
The group theorem uses the same split maximal torus hypothesis over `l`,
so this application leaves no group comparison to assume. It applies at
every point and every positive real depth, even if the split rank increases.

Fix a tame Galois extension `l/F` of ramification index `e` and a split
maximal torus of `G_l`. By `exists_tameLiftedFields` the maximal unramified
fields fit into compatible towers `F → l → L` and `F → K → L`, with `L/K`
cyclic Galois of degree `e` and the specified order scaling. Its Galois
group therefore has order prime to the residue characteristic. Write the
point as `g • x` and its image as `h • z` using the two apartment maps.
Apply the restricted group comparison with the given torus hypothesis to
the unramified apartment lifts attached to the two local data.

The proof uses the model comparison of `FacetKPTameLiftedLie` pointwise.
The lower model over the integers of `K` is transported by the inner
automorphism of the extension of `g`. The upper one over the integers of
`L` uses the extension of `h` followed by the isomorphism from `(G_l)_L`
to `(G_K)_L` through `G_L`. The group result identifies the preimage of
the upper integral points and gives their Galois stability. Applying
`LiftedLie.reflection` to the scalar extension of the initial vector to
`K` gives the corresponding Lie membership equivalence for the smooth
models. `LiftedLie.mem_lower` and `LiftedLie.mem_upper` identify the two
sides with the building lattices by adjoint compatibility and unramified
base change. The upper identification also compares the two scalar
extensions through the tower isomorphism. Coercing the nonnegative depth
product to the reals gives exactly `e * r`.

`kpLieTameDescentPositiveDepthSplit_of_splitWeilTorusDepth` also records
the direct reduction to the split torus depth comparison, supplied by
`splitWeilTorusDepth` in the group proof. This use of the
smooth models is motivated by Kaletha and Prasad, *Bruhat–Tits Theory: A
New Approach* (2023), §12.9.1, Theorem 12.9.2 and Proposition 12.9.4
(pp. 463–465), and the Lie filtrations in §§13.3.1 and 13.3.3 (pp. 470–471).
