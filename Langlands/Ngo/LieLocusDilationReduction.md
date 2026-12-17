# Scalar invariance of the regular loci

`lieLocusDilation_of_inputs` deduces `LieLocusDilationStatement` from
`LieRegularStatement` and `CharacteristicDilationStatement`. This gives
the invariance of the regular open used in the quotient of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §2.2.3, p. 31, and of the regular
semisimple open defined in §1.4, pp. 12–13.

Affine tests identify any realization of the adjoint action with
`Lie.adjointAction G`. Its commutation with scalar multiplication gives
the unique action on the universal stabilizer by `stabilizerScaling`.
The fibre dimension identity `stabilizerDimension_dilation` follows by
pullback, with no regularity hypothesis. Apply it to the two projections
on the product of the multiplicative group and the Lie algebra. The
openness part of `LieRegularStatement` identifies the regular open
with the dimension condition, so the two inverse images coincide.

On the toral quotient the discriminant of a dilated affine point is
the original discriminant times $t^{|\Phi|}$, where $t$ is the scalar unit
and $|\Phi|$ counts all the roots. Its basic open is
therefore unchanged. Testing at residue fields extends this equality
to arbitrary test schemes. Equivariance of the characteristic map now
gives the desired equality on the Lie algebra.

`lieLocusDilation` applies this reduction to `lieRegularStatement` and
`characteristicDilation`.
