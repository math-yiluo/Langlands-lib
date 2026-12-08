# Hermitian transposition of normalized parabolic induction

`inducedHermitianTranspose` proves `InducedHermitianTransposeStatement` over the real and complex fields. It formalizes the transposition in the Hermitian form of the duality argument in Mœglin–Waldspurger (1989), §I.9, p. 638.

The proof tensors the block pairings and integrates the pairing of the compact restrictions against Haar probability measure. Simultaneous right translation preserves this integral. For real Lie directions the parabolic contribution cancels the integral of the compact derivative, using the normalized inducing character and conjugate-opposite exponents. The compact Levi average produces test sections that give separation in both arguments.

The induced module on the source side of the surjection is admissible and has continuous compact coefficients. On each finite-dimensional compact multiplicity space, the separating pairing identifies the needed dual functionals with vectors of the conjugate-opposite induction. `exists_injective_hermitianTranspose` uses this identification to transpose the surjection and shows that the resulting injection commutes with the compact group and with the complexified Lie algebra actions.
