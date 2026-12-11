# Smooth local characters on a full slice

`fullSliceTestOfManifoldTest` uses the full norm-one subgroup and trivial
split Lie component to view a manifold test as a slice test. The integrated
actions agree after pushing the slice Haar measure forward to the group.

For an irreducible unitary representation, the regular character makes the
integrated actions trace class. Harish-Chandra's local smooth density theorem
then gives a smooth representative for their trace around a regular point.
On the intersection with the regular open set of the slice, integration
against smooth tests identifies this density with the given character.

The trace of a finite-dimensional representation is smooth because its
diagonal matrix entries are smooth. Multiplying the local character by
this trace and by a cutoff yields a compact smooth test that agrees with
the tensor character on a neighborhood of the point.
