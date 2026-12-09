# The place-model form of the normal Harris Lefschetz fixed-point sum

`cmHarrisNormalLefschetzModelCoefficient` is the composite of the scaled
transporter coefficient map along the second leg and the weighted reverse map
along the normal-cover leg. This is the composite whose closed-fibre restriction
defines `cmHarrisNormalLefschetzCoefficient`.

`cmHarrisNormalLefschetzFixedPointSum_eq_placeModelFixedPointSum` compares
uniformizer reduction of this composite before and after closed-fibre
restriction. The proof applies `cmHarrisUniformizerFixedPointSum_eq_of_restriction`
to the closed- and geometric-fibre squares of the two model legs and to the
closed-fibre descent identity for the residue Frobenius. The resulting equality
identifies the sum in the normal Lefschetz formula with the place-model sum for
the uniformizer-reduced composite at the same Frobenius power.
