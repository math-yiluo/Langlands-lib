# Cyclic patches for regular similitude orbital integrals

A regular semisimple similitude admits a cyclic vector in each matrix component by `regularCyclicBasis`. A fixed choice of these vectors remains cyclic on an open locus because the determinants of their cyclic basis matrices are continuous and nonzero there. Commuting cyclic matrices on these loci have the same commutant, by commutativity of each component commutant.

An equivariant norm with regular value makes its twisted stabilizer commutative. Multiplication by an element of this stabilizer therefore preserves the stabilizer action. At each parameter with regular norm, the open cyclic-vector locus gives a patch to which `integrable_locallyConstant_mul_orbit_of_cyclic` applies. On this patch the stabilizer agrees with the fixed one, the orbital functions are integrable, and the orbital integral with the fixed quotient measure is locally constant.
