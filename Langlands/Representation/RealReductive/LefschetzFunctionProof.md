# Lefschetz functions for an involution

`lefschetzFunction` applies `lefschetzFunctionReduction` to the Casimir multiplier theorem and `twistedEulerPoincarePrinciple` for the given real reductive group. Both inputs use the same universe for the admissible Hilbert representation. The finite-dimensional coefficient representation has its own universe. The reduction supplies a single test for all the representations and intertwiners in the trace identity, with support inside the prescribed neighbourhood of the maximal compact subgroup.

The construction is based on J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991), Proposition 12 and its proof, pp. 615–616. The coefficient convention takes the dual of Labesse's coefficient. `LefschetzFunctionReductionProof` explains the use of scalar Casimir regularization for the general group.
