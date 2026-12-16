# Reduction of stable unitary descent to two local inputs

For the Harris division datum `D` and signature charts `C`,
`ClozelUnitaryDescentSupercuspidalReductionStatement D C` is the implication

```lean
UnitarySphericalFundamentalLemma → HarrisClozelRealPlaceInputs →
  ClozelUnitaryDescentSupercuspidalStatement D C
```

The first premise asserts stable matching for every spherical Hecke function
and every spherical base change in the specified unramified charts. The second
asks for both `NoncompactPlacePair n` and `CompactPlacePair n` in every rank
`n`. Spherical base change existence and twisted trace nonvanishing at nonsplit
finite places are absent from the premises.

The conclusion retains the full hypotheses of the descent proposition,
including supercuspidality at the divided place `w`. It requires a single
closed irreducible unitary summand for the finite-place and archimedean
conclusions. In particular the choice of summand precedes the choice of the
level `Kf` and of the coefficient system.

## Origin

This is an internal reduction of the supercuspidal variant of Clozel's
Proposition 4.11. It combines the existing proposition in
`HarrisClozelUnitaryDescentSupercuspidalStatement` with the two premises from
`UnitarySphericalFundamentalLemma` and `HarrisClozelRealPlaceInputs`. The
latter modules specify the normalizations of the matching and test functions.
