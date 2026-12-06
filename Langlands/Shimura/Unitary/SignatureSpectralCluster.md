# Spectral projectors for separated clusters

Fix a subset of the indices of a diagonal tuple. For each value indexed
outside the subset, take one minus the product of the linear factors
belonging to the subset, divided by its value at that outside value.
Each such expression is one on the subset and zero at its chosen
outside value. Their product therefore gives the projector onto the
subset of diagonal coordinates.

The denominators are nonzero when the values inside and outside the
subset are distinct from each other. Repetitions within either subset
are allowed. The same polynomial expression on matrices is equivariant
under conjugation and is continuous in the tuple and the matrix on this
separation domain.
