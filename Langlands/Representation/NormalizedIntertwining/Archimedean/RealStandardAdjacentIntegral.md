# Slicing real standard modules for adjacent integrals

`AdjacentIntegral.pairSlice` restricts a standard-model inducing function at an ambient compact point to the consecutive two-block slot. The induction-in-stages slice removes the half-modulus contributed by the surrounding blocks, so the two selected parameters are unchanged. `AdjacentIntegral.pairSlice_changeExponents` proves compatibility with the flat identifications by comparing the restrictions to the local compact group and applying principal-series covariance.

`AdjacentIntegral.integral_eq_pairSlice` compares the ambient coefficient at the compact point with the local integral at the identity. It reindexes the product measure by the inversion-coordinate equivalence and uses the determinant of absolute value one at every integration point.
