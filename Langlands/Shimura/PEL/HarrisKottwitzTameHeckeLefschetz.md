# The Lefschetz number of one tame double coset

`cmHarrisTameHeckeLefschetzNumber` is the alternating generic trace for the
normal refinement, divided by the refinement's index in the Hecke
intersection. It uses the lattice exponent of the forgetful leg and the
least scaled lift of the transporter. The trace uses Frobenius at the
conjugate place and the cohomological range from degree zero through
\(2(n-1)\).

`cmHarrisTameHeckeLefschetzNumber_eq_pointCount` identifies this number with
`cmHarrisTameHeckePointCount` at the original place for a positive Frobenius
power. It uses the proper integral division models and the
Frobenius-correspondence Lefschetz formula for the two special fibres.

The integral tower gives the two generic-fibre squares, and the deck
action on a quotient representative restricts to the inverse-right
transition. A coefficient uniformizer supplies the positive-power
reduction system. `cmHarrisNormalLefschetzFormula` then gives fixed-point
finiteness and identifies the scaled generic trace sum with the normal
fixed-point sum. `cmHarrisNormalLefschetzFixedPointSum_eq_placeModelFixedPointSum`
expresses that sum using the reduced model coefficient.

The weighted comparison `cmHarrisNormalLefschetzModelFixedPointSum_eq` and
the refinement formula `cmHarrisPointCountHeckeConjugateRefinementSum_eq`
relate the reduced model sum to the original point count. Cancellation
uses the nonzero lattice and transporter scales, the nonzero power of the
coefficient residue prime, and the nonzero index computed by the finite
refinement quotient.
