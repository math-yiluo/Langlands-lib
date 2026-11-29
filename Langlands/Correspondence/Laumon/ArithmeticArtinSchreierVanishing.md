# Compact cohomology of the arithmetic Artin–Schreier line

The computation uses the character projectors of the finite étale Artin–Schreier cover over the ground field. Multiplication of the projectors follows by reindexing the sum of deck translations. The trivial projector splits off the constant line and is orthogonal to the nontrivial character projector.

The coordinate comparison `artinSchreierCoordIso` identifies the sheaf obtained from the affine coordinate with the character summand of the covering. The coordinate defines the identity map into the affine line, so the comparison is pullback along the identity.

The finite cover has exact pushforward. Its pushforward of the unit therefore gives the degree-zero object used for the two retracts. Proper comparison and composition of compact-support pushforwards identify the compact cohomology of this object with that of the constant line on the source affine line. The trivial retract has the same compact cohomology, `E(-1)[-2]`. After tensoring with the inverse twist, its split inclusion becomes a split monomorphism of the tensor unit into itself. Endomorphisms of the tensor unit commute, so the inclusion is invertible. Orthogonality then sends the other retract to zero.

This is the affine-line Artin–Schreier vanishing used by Laumon in the proof of Proposition (1.2.2.2) on printed pp. 142–143 of *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de Weil* (1987).
