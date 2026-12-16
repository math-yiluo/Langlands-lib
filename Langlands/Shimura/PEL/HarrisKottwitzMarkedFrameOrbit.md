# Orbit comparison for two marked fixed points

Given two `MarkedFrame`s with the same rational object and comparisons,
`MarkedFrame.orbitOf_eq_iff` expresses equality of their level orbits using
only the marked levels and the integral crystals. The two points and the two
markings can vary independently. This is a derived form of
`RegularTripleOrbitalData.orbitOf_eq_iff_coordinates`.

`transportedLevel` pushes the tame level of the tuple to the common Tate
space along the marking. `integralLocus` tests whether the period covector
on the common object takes Witt-integral values on the pullback of the
point's integral crystal along the inverse marking.

The criterion asks for one element of the diagonal subgroup. In the tame
comparison its inverse acts by right multiplication to take the first
transported level to the second. In the period comparison a vector belongs
to the second integral locus exactly when its right product with the
crystalline component belongs to the first. To prove this, apply the
coordinate criterion with the common residue shift. The two `level` fields
identify the tame orbits, and expanding the inverse of a product gives the
action on the Tate space. The two `lattice` fields identify the tests with
membership in the corresponding shifted period lattices.
