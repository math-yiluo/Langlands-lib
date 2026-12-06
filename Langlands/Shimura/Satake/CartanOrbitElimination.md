# Elimination with a twisted coefficient relation

`cartanOrbitElimination` proves `CartanOrbitEliminationStatement` by induction
on the number of dominant points below the dominant support. This set is
finite by the Cartan datum. For a maximal dominant coefficient, the proof
subtracts a scalar multiple of the corresponding triangular element.
Subtraction preserves the twisted coefficient relation and support in the
allowed set. Triangularity keeps the new dominant lower set inside the old
one, and maximality ensures that the canceled point drops out. If the
dominant support is empty, the unit factors make all coefficients vanish.
