# Naturality of transport of cameral points

For a commutative square of test rings over a change of root datum,
`OverEquiv.cover_map` proves commutation of the induced cover ring maps
on elementary tensors and extends by additivity. Applying this identity to
the units assigned to each transported character proves `points_map`.
The transported characters suffice because the lattice map is surjective.
`eval_points` specializes the same character formula to two compatible
evaluation maps into one ring. These lemmas express the functoriality of
`CameralPointTransport` needed when changing a frame and restricting a point.
