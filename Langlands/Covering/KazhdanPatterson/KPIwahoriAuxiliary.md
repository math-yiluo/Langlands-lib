# Integral auxiliary pairs over the Iwahori radical

`KPTraceCoverData.iwahoriAuxiliary` proves `IwahoriAuxiliaryStatement`.
In rank $m+1$ with $m>0$, at any finite place where $n$ is a unit, there is
a supercuspidal component with trivial scalar character and an
`IwahoriPair`. This strengthens the conclusion of `integralAuxiliary_of_tame`
by recording two support conditions for the same pair. If the linear test
is nonzero at $g$, then $g^n$ belongs to the Iwahori radical. If the
covering test is nonzero, its argument projects into the radical.

The proof takes the component of `kpAffineUnitTrace` and uses the affine
root sum and pullback from the construction of `kpAffineIntegralPair`.
Every translate contributing to the root sum sends $g$ into the radical
and leaves its $n$th power unchanged. The pullback vanishes off the
compact subgroup mapping onto the radical. As in the affine construction,
local equality of sheet volumes identifies the source trace factor, and
`kpAffineCoverTrace` gives the natural trace ratios. The matching and
cuspidality statements here are those of `IntegralPair`.

`twistedLinear_iwahoriPair` identifies the normalized linear trace with
that of any `RealizedTwist` along a completion isomorphism with continuous
inverse. The valuation of the transported determinant is trivial on the
radical. Indeed, its kernel is open there and hence has finite index by
compactness, while a positive power can be one in the value group only
for the identity. Applied to $g^n$ this also gives valuation one for $g$.
Consequently the unramified character is one on the determinant throughout
the support. Weighting the test by this character leaves the test unchanged,
which gives the distribution trace equality.
