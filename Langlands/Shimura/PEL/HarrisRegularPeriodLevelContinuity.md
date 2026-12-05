# Continuity of level coordinates of regular periods with a fixed finite frame

The level coordinate `periodLevelEquiv` sends the class of a regular period to
a form-class index and a point of the double coset space
`Sh_K = G(ℚ) \ (X × G(𝔸_f)) / K`. This module proves that it is continuous along
families whose finite data are frozen.

- `continuous_positiveDomain_of_kottwitzI`: a family of points of the positive
  Harris domain is continuous as soon as the complex structures at `i` of its
  points vary continuously in some real linear coordinates of the real algebra.
  The domain is a closed subspace of the space of its matrix complex structures
  (`isClosedEmbedding_harrisDomainMatrix`).
- `continuous_periodLevelEquiv_of_twist` (**continuity of level coordinates**):
  let `y_t` be regular periods, indexed by a topological space `T`, with the
  finite frame of a fixed period `x`, with twist forms that are positive
  rational multiples of the twist form of `x`, and with complex structures at
  `i` varying continuously in some real linear coordinates. Then
  `t ↦ periodLevelEquiv K (classOf y_t)` is continuous for the discrete
  topology on the index. By `exists_periodLevelEquiv_classOf_of_twist` all these
  classes have the same index and the same finite coordinate, and their domain
  coordinate is the conjugate by a fixed real unit of the complex structure of
  `y_t`, which varies continuously.
