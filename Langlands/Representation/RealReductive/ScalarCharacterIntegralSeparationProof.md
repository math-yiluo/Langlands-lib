# Proof of reduction to scalar infinitesimal characters

`scalarCharacterIntegralSeparation` uses induction on the dimension of the Hilbert space. In an irreducible representation, a submodule of the Harish-Chandra space is already closed in the ambient space and its image is invariant under the group. Hence the Harish-Chandra module is irreducible. The centre acts by a scalar character by `irreducibleGKInfinitesimalCharacter`, so the integrated action vanishes by the premise.

In the reducible case an invariant proper nonzero subspace and its orthogonal complement carry smaller representations. The adjoint condition implies invariance of the complement and is inherited by both restrictions. The two projections decompose every vector, and inclusion of each summand commutes with the integral. The induction hypothesis gives vanishing on both.
