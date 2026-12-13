# Lefschetz functions from Casimir multipliers

`lefschetzFunctionReduction` proves `LefschetzFunctionReductionStatement` by applying `lefschetzFunctionCasimirReduction` to `casimirDensityRegularization`. The two hypotheses left in the implication are the multiplier laws and the twisted Euler–Poincaré principle.

The extra regularization lemma matters for disconnected groups. Schur's lemma on an irreducible Harish-Chandra module gives a scalar for the invariant Casimir. The compact group may still permute characters of the enveloping centre. The action formula for a compact density only needs the Casimir scalar. The reduction uses shrinking profiles from the multiplier laws to interpolate at the finite coefficient spectrum, then applies this action formula. Casimir vanishing treats the other scalars and finite-length trace additivity gives the assertion for the original representation.

The compact-density construction follows J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991), Proposition 12, pp. 615–616. The reduction using a single invariant quadratic element and the separate regularization lemma accounts for the group hypotheses in Lean.
