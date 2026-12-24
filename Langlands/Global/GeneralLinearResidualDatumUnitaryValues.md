# Imaginary values of the inversion coefficients

`DatumGramContour.HasUnitaryValues` says that for every Weyl index $i$,
every `HasLeviContinuation` at $i$ agrees with $g_i$ on purely imaginary
block coordinates, after applying `datumBlockParameter` to those coordinates.
The assertion compares values whenever such a continuation is given.

`HasChamberAverage.unitaryValues` derives this from chamber agreement,
a positive block count and `IsInversionNumerator`. The proof uses the
following form of meromorphic uniqueness.

1. The real parts in decreasing weak order define a convex region. Hence
   the region lies in the component containing zero of the open set on
   which the numerator is holomorphic.
2. `exists_gap_regularAt` converts the Levi continuation threshold to a
   lower bound on real gaps. `exists_orderedPath` gives a centred point
   beyond this and the chamber threshold with every ordered gap greater
   than one. Regularity is open in independent block coordinates by
   `isOpen_regularParameter_inCoordinates`. Thus on a neighbourhood the
   two coefficients agree with the same Levi average and their inversion
   denominator is nonzero.
3. Write $P$ for the product of the same-label inversion factors and
   $H$ for the Levi continuation pulled back by `datumBlockEquiv`.
   Apply `eq_of_hasLocalDenominators` on the component in step 1 to
   the numerator $R_i$ and $PH$. The former has denominator one, and
   multiplying each local numerator for $H$ by the entire polynomial $P$
   supplies the latter's local representations. The identity $R_i=PH$
   extends from step 2 to the part of the component in the open dense
   domain of $H$.
4. `datumBlockParameter_imaginary` puts the whole imaginary subspace in
   that domain. Every factor $z_j-z_k-1$ has real part $-1$ there, so
   cancelling $P$ gives the asserted values.

This comparison uses the meromorphy and regular chamber clauses of
`HasLeviContinuation`. It makes no sign assertion on an equality plane.
