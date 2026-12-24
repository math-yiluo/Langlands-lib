# Ordinary Jordan slices from the local quotient class

For the ordinary decomposition in Arthur, *A stable trace formula II.
Global descent formulas*, §1, pp. 11–13, the semisimple index is a class
modulo the central torus. This module shows how the local quotient class
determines the ordinary labels in the distribution basis.

Assume that $S$ contains every infinite place. For a tuple $x$ in a fixed
component, `projectClass_eq_iff_mem_heightOrbit` identifies the inverse
image of its projected conjugacy class with the orbit under central
translation and conjugation in the height domain. The unrestricted
conjugator comes from `projectClass_eq_iff_mem_orbit`. The height
correction theorem supplies a conjugator in the domain with the same
action on $x$. The converse follows by projecting a translated conjugate.

Applying this description to a representative of a semisimple orbit
proves `projectClass_eq_quotientClass_iff` and `quotientClass_injective`.
In particular, `JordanSlice.mem_ordinaryLabels_iff` tests an arbitrary
ordinary label by equality of its projected semisimple class with the
specified class of the slice.

For a `RationalFibre.BoundedRep`, `heightPoint` uses boundedness and the
product formula to place the rational tuple in the domain. `orbit_eq`
identifies its orbit using the fibre condition. Each local entry is
semisimple since conjugation preserves semisimplicity and the central
torus acts by commuting semisimple factors. Finally `mem_ordinaryLabels`
applies the class test to any slice over this projected tuple.
