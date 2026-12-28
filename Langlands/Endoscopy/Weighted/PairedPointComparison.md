# Comparing paired products by twisted counts

Fix two paired tables $X,Y$, measured product rows realizing them and a partition as in `PairedBranchCells`. At each Levi $L$, write $K_L$ for the intersection of the two projected relation lattices and $S_{i,L}$ for the projected saturation on side $i$. `referenceVolume` is the covolume of $K_L$ in the common coordinates of `InducedTruncationLattice`.

`JointLift.matches_of_points` gives a sufficient condition for the product table to match on the whole paired interval. For a joint generic lift and an embedding of its splitting field into a separable closure, let $n_i$ be the order of the continuous first cohomology of its character lattice on side $i$. Fix a nonzero complex scalar $c_L$ for each Levi, shared by the two sides. Use the normalized trace pair of `PairedTraceCenters` with the relations of the joint lift, the ordinary product table and a prescribed paired table of fine traces at each Levi.

The hypothesis `ProductRows.Partition.Points` requires the following data at each $L$.

1. For every eligible subsystem on either side, use the corresponding whole product row and its given chamber partition. Pull back $S_{i,L}$ to its top relative space. At every twist, `NodeTraces.BasedPointsAt` asks for based twisted counts in general position with the coefficient
   $$b_{i,L}=c_L n_i\operatorname{covol}(K_L).$$
   The other factors are as in `LeviSpectra`, with field size $q$, exponent $d$ times the cardinality of the subsystem and invariant group order given by the index for the trivial datum. The chosen character trace must have the open realization with the indicated fine terms and exponents $d$ times the differences of root counts.
2. The two original fine values at $L$ must have a `WeilTrace.SupportedPair` as in `PairedTraceComparison`.

These are geometric hypotheses. The result does not construct the point groupoids or their trace realizations.

## Proof

By `JointLift.character_orders` in `PairedCharacterInflation`, the two $n_i$ are the torsion orders used in the normalized trace pair. `Points.matches` works for arbitrary elliptic relations with these orders. On both sides the projected saturation is commensurable with the first relation lattice by `PairedCovolumes` and `PairedInterval`. Therefore each transported lattice has a basis, and `inRow_scale` shows that dividing $b_{i,L}$ by its covolume gives
$$c_L n_i [S_{i,L}:K_L].$$
This is exactly the coefficient of the normalized trace data. The base chamber permits the use of `BasedPointSpectra` at each twist, yielding `SpectraAt`. Together with the supported pair this gives `ProductRows.Comparison`. The normalized pair is compatible by `normalized_compatible`, so `Comparison.matches` in `PairedMeasuredProduct` finishes the proof.
