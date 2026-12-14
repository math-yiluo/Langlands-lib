# Fourier invariance for the Hermitian phase series

`quadraticPhaseSeries_adelicFrame_fourier` specializes the Fourier identity of `QuadraticPhaseSeries` to the trace pairing and the phases indexed by symmetric rational units. It assumes a finite-dimensional simple rational algebra, an invertible symmetric coefficient, a Haar measure giving the diagonal subgroup a fundamental domain of mass one, integrability of the function and its Fourier transform, absolute summability on the lattice, and Poisson summation for translates of modulations. The series includes evaluation at zero and the integral as well as the phase integrals.

The change of variables `continuousFrameRight` multiplies the triples on the right by a rational unit in both components. Multiplication and its inverse are continuous in the module topologies. The involution and trace are continuous by linearity, so the adelic pairing and phases are continuous by continuity of the character.

For `measurePreserving_of_latticePermutation`, uniqueness of Haar measure makes the pushforward a scalar multiple of the original measure. Its absolute continuity lets us pull the fundamental domain back under the automorphism, using the permutation of the subgroup. Both domains have mass one, forcing the scalar to be one. This argument also applies to the continuous right action by `adelicFrameRight_permutes`.

Finally `HermitianAdelicPairing` supplies the polarization and inversion laws, triviality on the rational subgroup and separation of its nonzero elements. The permutation of the frequency index is $t\mapsto-t^{-1}$. These facts give all the character and change of variable hypotheses of `quadraticPhaseSeries_fourier`.
