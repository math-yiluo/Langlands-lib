# Cartan word polynomials for the graded Verma trace

The negative letters of a sorted weight basis index the variables in `highestWeightVermaWordPolynomial`. The graded trace of a Cartan word is the evaluation of this polynomial at the Hahn monomials with the negative-root degrees and at their geometric sums.

Restrict a PBW exponent tuple to its negative indices and extend it back by zero. Under this equivalence the degree, the Cartan weight, and the diagonal multiplier keep their respective sum or product formulas. Reindexing each degree fiber identifies the coefficient formula of `CartanVermaTrace` with that of `HahnGeometricWord`.
