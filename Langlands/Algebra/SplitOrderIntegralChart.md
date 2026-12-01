# Integral orders in a split matrix chart

Over a characteristic-zero field the regular trace pairing of a finite-dimensional
simple algebra is nondegenerate. The regular-trace dual basis recovers coordinates
by pairing an element against the dual basis vectors. This formula also holds over
an extension field. Scalar extension preserves the trace of a linear endomorphism,
and conjugacy preserves it under an algebra chart.

`integralSplitChart` adjusts a split chart by the generated column lattice.
Assume that the multiplication coordinates and the coordinates of the regular-trace
dual basis are integral in the extension field. Then the adjusted chart puts all
basis matrices in the matrix order. The image of each dual basis vector belongs to
the same order. For an integral matrix its product with each such image has integral
regular trace, as shown by computing left multiplication on the standard matrix
basis. The coordinate formula therefore gives integral coordinates for the preimage
of every integral matrix. Conversely, any integral linear combination of the basis
matrices has integral entries.
