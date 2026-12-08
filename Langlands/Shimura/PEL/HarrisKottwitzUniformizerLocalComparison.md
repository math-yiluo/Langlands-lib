# Closed-fibre restriction of the uniformizer fixed-point sum

`cmHarrisUniformizerFixedPointSum_eq_of_restriction` identifies two coefficient constructions for the same geometric correspondence. One reduces the coefficient system on the model by powers of the uniformizer and then restricts to the closed fibre. The other restricts to the closed fibre before reduction. Both pull back the resulting system to the geometric fibre and use its induced Frobenius coefficient map.

`cmHarrisUniformizerGeometricRestrictionIso` pulls the closed-fibre comparison `cmHarrisUniformizerInverseImageIso` back to the geometric fibre. Naturality of `frobeniusCoefficient` gives the Frobenius square. For the correspondence square, `cmHarrisUniformizerCorrespondenceCoefficient_geometric` gives the comparison on the closed fibre, and naturality of the inverse-image square on each leg carries it to the geometric fibre. The resulting isomorphism preserves the fixed-point sum by `fixedPointSum_eq_of_iso`.
