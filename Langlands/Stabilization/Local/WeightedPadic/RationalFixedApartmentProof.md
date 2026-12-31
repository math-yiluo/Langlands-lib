# Coordinates and roots on the fixed apartment

Transport the corrected torus action to the Euclidean space of `RationalApartmentMetric`. Invariance makes it an isometry. It preserves the root set because the inverse torus action pulls a relative root back to another relative root, and the real lattice pairing is invariant under simultaneous transport.

Choose orthonormal coordinates for the kernel of this isometry minus the identity. Write `j` for the resulting isometric inclusion and `p` for its adjoint. Pulling `j` back through the original coordinates gives `f`, with exactly the required range and induced metric.

The Riesz representative of each character evaluation in the ambient coordinates projects by `p` to the representative of its restriction. The fixed generic cocharacter supplies a vector in the range of `j` pairing nontrivially with each ambient root. Consequently no projected root vanishes. The theorem `fixedApartmentRoots` now applies, and the membership characterization follows by taking the finite image under `p`.
