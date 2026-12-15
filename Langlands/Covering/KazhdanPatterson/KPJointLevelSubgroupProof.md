# From joint local levels to a finite-level subgroup

`kpJointLevelSubgroup` identifies trivial infinite projection in the group
scheme model with membership in `kpFiniteAdelicCover` by the infinite
coordinate homeomorphism. Every image under `traceFiniteMap` has this
property.

To see relative openness at the identity, impose three conditions in the
restricted product.

* At every outside finite place use its lifted integral level. This is
  open by the compatibility of `traceLocalEquiv` with the tame splitting.
  In each principal part of the restricted product topology only finitely
  many additional restrictions are needed, as shown by `open_outside`.
* At the selected places pull the given open subgroups back by the inverse
  local coordinate equivalences.
* At the finitely many infinite places use neighborhoods in which only the
  identity lies over the identity. These exist by local injectivity.

The open quotient map sends their intersection to a neighborhood of the
identity. For an element of this image over the finite adeles, an upstairs
representative in that intersection has trivial projections in all the
infinite coordinates, by evaluation of the adelic projection. Hence its
infinite coordinates themselves are trivial. The lemma `mem_joint` removes
the selected finite coordinates one at a time by multiplying by inverse
single insertions, leaving an element of the outside level. The original
representative thus belongs to the joint level, and discarding its infinite
coordinates leaves it unchanged. This proves the neighborhood condition.
