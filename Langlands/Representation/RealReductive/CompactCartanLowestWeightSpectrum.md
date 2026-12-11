# Compact Cartan weights of the lowest weight factor

`HasPositiveRootShiftWeights` means the compact Cartan weight spaces span the module and every occurring weight differs from a given weight by a sum of roots from the chosen positive system.

`exists_hilbertLowestWeightRepresentation_with_weights` constructs an irreducible finite-dimensional Hilbert representation whose Harish-Chandra module has weights of this form with base weight \(-2\rho\). The weight space at \(-2\rho\) is a line, and its generator is killed by all negative root spaces.

`exists_hilbertLowestWeightRepresentation_with_weights_and_involution` gives a linear involution on the same module. It intertwines the Lie action with its twist by the Cartan involution and acts by a scalar with square one on the lowest weight line.

The proof takes the orbit span of the negative-root wedge in the adjoint exterior power, passes to an irreducible quotient carrying the exterior Cartan involution, and transports that quotient to its Hilbert realization. The combined map intertwines the Cartan actions. The exterior power has a weight basis with the stated root bound and a unique basis vector of weight \(-2\rho\). The subquotient weight-space formula gives the same bound and an upper bound of one on the dimension of the bottom space. The wedge survives in the irreducible quotient, giving a generator and preserving its negative-root annihilation. Conjugating the quotient involution through the Hilbert model isomorphism preserves its Lie covariance and its action on the generator.
