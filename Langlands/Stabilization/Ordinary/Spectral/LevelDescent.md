# Gluing maps and subspaces on projected tests

Arthur, *A stable trace formula III*, §9, pp. 131–132, uses (9.1) and
(9.2) as the set of places varies. The central projection in *A stable
trace formula I*, §3, (3.6), p. 40, lets one compare the resulting tests
on an adelic space. This module derives a linear gluing result and a
criterion for restricting the comparison to subspaces.

Fix ordinary central data $A$, a compact open subgroup $U$ of the finite
adelic group, and a finite set $S$ of places. `LevelsAbove A U S` consists
of levels $L$ with $S\subseteq L.V$ and outside subgroup
`outsideLevel U L.V`. `LevelsAbove.Conditions` requires compactness of
$U$, preservation of the central subgroup under restriction to each finite
set of places followed by extension by the identity, and closedness of
`domain A.Z`. The group scheme has affine total space and is locally of
finite type over the number field.

* `exists_rep` uses `eventually_adelic` to present each element of
  `A.project.range` by a test at one of these levels. `eventually_common`
  combines the same result for zero with `Enlarges.eventually_of_outsideLevel`.
  For every sufficiently large set of places there is a level there
  enlarging both of any two given levels.
* A family of linear maps from the level spaces to a complex module is
  `Compatible` if enlargement preserves its values. Equality of two adelic
  extensions implies equality of the enlarged tests by injectivity at a
  common level. Hence `eq_of_adelic_eq` gives equal values. In
  `existsUnique_descend` one chooses a representative of each adelic test
  and evaluates there. The common level gives additivity, the original
  level gives scalar compatibility, and coverage gives uniqueness.
* For subspaces $K_i$ of the level spaces, `subspace K` is the supremum
  of their adelic images. If enlargement preserves membership, the images
  are directed. Then `mem_subspace_iff` identifies the supremum with the
  union, and `eventually_rep_mem` gives representatives in the prescribed
  subspaces at every sufficiently large set of places. If enlargement also
  reflects membership, `adelic_mem_iff` recovers each $K_i$ by inverse image.
* `vanishes_iff` tests vanishing of a descended map on `subspace K` by
  vanishing of each level map on $K_i$. This uses only the supremum property
  and the evaluation identities.

The comparison is algebraic. Applying it to unstable tests requires a
separate identification of the relevant kernels and their behavior under
enlargement. No continuity of a glued map or spectral stabilization is
asserted here.
