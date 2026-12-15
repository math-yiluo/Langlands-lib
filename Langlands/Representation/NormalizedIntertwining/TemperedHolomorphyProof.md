# Holomorphy and nonvanishing of normalized intertwining operators for tempered blocks

`temperedHolomorphy` proves `TemperedHolomorphyStatement`, property (2) of
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.1. For tempered blocks
with nonnegative real gaps on inversions, there is a regular normalized
presentation at the given parameter, and every regular value is nonzero.

The proof applies `temperedHolomorphyReduction` to the normalized cocycle,
existence of unnormalized presentations and of inversion pair factors,
adjacent unitary holomorphy, and strict tempered holomorphy and nonvanishing.
To obtain the adjacent inverse relation, specialize `normalizedCocycle`
to two copies of the same adjacent swap. Together with `adjoint` this gives
adjacent unitary holomorphy by `adjacentUnitaryHolomorphy_of_adjoint_inverse`.
The reduction uses the adjacent cases for holomorphy. For nonvanishing it
composes the given value with a regular value to obtain the value for the
permutation that sorts real parts with ties in original index order. The
inversions of that permutation have strictly positive real gaps.
