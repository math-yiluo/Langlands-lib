# Transport of periods across a period neighborhood

A `ComplexPeriodNeighborhood` of an abelian scheme `A` over a complex base
`S` is a path-connected open set of complex points of `S` with an integral
basis of the period lattice of every fibre, such that the complex structures,
the endomorphism matrices and the torsion sections vary continuously in these
bases. This module turns such a neighborhood into transport maps between the
periods of its fibres and records what they preserve.

- `periodTransport q r` is the change of coordinates from the period basis at
  `q` to the period basis at `r`, an isomorphism of the integral period
  lattices; `rationalPeriodTransport` is its rationalization.
- `endomorphismMatrix_eq`: the matrix of an endomorphism of the family in the
  period bases is the same at all points, because it is a continuous
  integer-valued function on a connected space. Hence the transports
  intertwine the period maps of every endomorphism of the family
  (`periodTransport_periodMap`) and, after rationalization, of every rational
  endomorphism pulled back to the fibres (`rationalPeriodTransport_fiberPeriodMap`).
- For a rational algebra action `i : D →ₐ[ℚ] End0 A`, `fiberAction i q` is the
  action on the fibre at `q`, defined as the action of the pullback of the
  family with its action along the point. `regularPeriodTransport` is the
  rational transport as a map of `D`-modules, and `transportedFrame` moves a
  rational regular frame (an isomorphism of the regular module `D` with the
  rational periods) from one fibre to another.
- `realCoordinates q` identifies the Lie space of the fibre at `q` with
  `ℝ^rank` through the period basis. The rational transport preserves real
  coordinates (`realCoordinates_rationalPeriodTransport`), so in the real
  coordinates of a fixed frame the complex structure of the transported frame
  at `r` is the matrix of multiplication by `i` at `r`
  (`realRegularPeriodHom_transportedFrame`). Since those matrices vary
  continuously, so do the transported complex structures
  (`continuous_realRegularPeriodHom_transportedFrame`).

This is the classical description of a family of complex tori by its local
system of period lattices. On a period neighborhood the lattices are
trivialized by the chosen period bases, the integral structure and the
endomorphisms are constant in these bases, and only the complex structure
moves.
