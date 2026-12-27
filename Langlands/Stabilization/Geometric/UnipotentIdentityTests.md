# Ordinary test formulas on the selected identity levels

The unipotent return calculation for J. Arthur, *A stable trace
formula III. Proof of the main theorems*, §9, pp. 128–131, uses
the ordinary orbital measures and the change of places of *A stable
trace formula I. General expansions*, §1, (1.4), and §2, pp. 30–34.
This module constructs the ordinary test data at a selected
identity level from the interval expansions in `OrdinaryIntegrals`.

`Pair.splitLifts` uses the restriction of the rational series
to label the original factor of each enlarged lift. Its other
factor is the bounded class in that same restriction. In
`OrdinaryIntegrals.induced_tensor`, transitivity replaces induction
to the top by restriction followed by induction at the original
places. Interchanging the two finite sums and applying the
constant term formula evaluates the inner sum on the given Levi
test. The compatibility of the weighted and diagonal factors
then reduces the identity to the tensor formula for the series.
This argument works with any constant term in the prescribed
relation and uses no division by the weighted orbital integral.

`LeviData.integralTests` uses the ordinary expansion on the Levi
interval with independence supplied by unipotent interpolation.
The invariant projections and the measure coordinate statement
give the test identities at the original group and at every
enlarged level. The old labels are unipotent by construction,
so the identity support theorem applies to induction on each
proper Levi. The diagonal restriction formula supplies the
ambient tensor law. The preceding induced tensor computation
and the specified nonvanishing at the added places supply the
proper Levi laws. The ordinary interval expansions, their
splittings and the invariant origins of the specified series
are hypotheses, together with the identity bases and the
listed induction, projection and measure statements.
