# One finite expansion for central projection

`RawInvariant.projection_iff_single` is a derived criterion for applying Arthur, *A stable trace formula I*, §2, (2.4) and (2.6), in the rational descent of *A stable trace formula II*, §1. Fix an invariant basis label $e$, the levels $K$, a central quotient and a raw coefficient family $f$. Under `RationalComponentRatioStatement`, `RawInvariant.Projection` at $e$ is equivalent to the following three conditions.

1. One finite expansion over simultaneous rational classes at $e$ has all raw coefficients given by $f$ and gives the required elliptic coefficient.
2. For every row of this label whose pair meets the levels outside $S$, $f$ at its representative and measure vanishes if the source semisimple weight is zero.
3. On such rows, the product of $f$ with the orbital ratio to the basis is constant under `SameRationalClass`, allowing a change of orbital measure. The relation preserves the label, so `Compatible` need only specify the label of the first row.

The second condition is equivalent to `Support`. For nonzero weight one divides by the product of the weight and the reciprocal order of the component stabilizer. That order is nonzero by `RationalPair.stabilizer_ne_zero`. The zero-weight case uses the zero scalar.

For necessity of the third condition, fill the two raw entries with the actual values of $f$. Changing a single row in a projection shows their masses are equal by `Projection.mass_eq`. The central unit stabilizers agree by `SameRationalClass.unitStabilizer_eq`, and their common order is nonzero, so the reciprocal order cancels. Conversely `Compatible.mass_eq` inserts the same reciprocal order on both sides. Coverage gives a map from the first expansion to any other realized expansion, and uniqueness in each expansion together with symmetry and transitivity of rational equivalence makes this a bijection. Equality of matched masses transports the finite projection formula.
