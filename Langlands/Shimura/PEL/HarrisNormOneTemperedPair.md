# The norm-one projection on archimedean pair data

The real matrix chart and its inverse are continuous because their
finite-dimensional real linear maps induce continuous maps on units and
leave the multiplier coordinate fixed. The chart preserves the similitude
multiplier and sends real scalar points to scalar matrices. The two normalizations
by the positive square root of the absolute multiplier therefore agree on the Harris
stabilizer. `normOneCompactChart` identifies its norm-one part with the unitary
compact subgroup in matrix coordinates. The projection from the actual stabilizer
to this matrix compact subgroup is continuous, since it is given by the continuous
real matrix chart followed by scalar normalization.

The tangent comparison differentiates the multiplier through its expression in the algebra coordinate and uses the real and imaginary parts of each matrix entry for the remaining derivatives. The matrix normalization lemma then identifies the differential with `normOnePairLieProjection`. This projection intertwines the adjoint actions by the chart comparison and `harrisUnitaryPairProjection`.
