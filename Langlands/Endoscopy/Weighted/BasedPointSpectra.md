# Twisted counts for a prescribed truncation lattice

`InvariantCut.BasedCounts` is a version of the general-position condition in `GeneralPointSpectra` with a lattice $\Lambda$ specified in the relative space for $N$. For a fixed base chamber $P$, the vectors used on the chamber partition are
$$
H_Q(t)-H_P(t).
$$
Subtracting the base height preserves all chamber differences. `HeightBlock.ChamberCells.based` therefore uses the original regions and samples, and their masses agree by definition. The projected height of $P$ itself is zero, so it belongs to every lattice. This allows the use of the hit count formula even when the original projected heights need not belong to $\Lambda$.

The condition asks for one choice of base chamber, face over $N$, finite invariant group of order $n$, class map and character. For every parameter in general position it requires `TwistedPoints` on these based cells with the given coefficient $b$, field-size parameter $q$ and exponent $r$. The trace at the chosen character must satisfy the prescribed predicate $H$. No existence of these point counts is asserted here.

`BasedCounts.genericSpectrum` assumes a lattice basis for $\Lambda$. It supplies a fundamental domain of nonzero volume and proves the generic spectrum condition with coefficient $b/\operatorname{covol}(\Lambda)$. Almost every point of the relative space lifts to a parameter in general position by `TruncationPosition`. At such a point, apply `TwistedPoints.spectrum` from `TwistedCellCounts` with the zero projected base height. These are precisely the Fourier equations for the truncation data using $P$. Restrict the almost everywhere statement to the chosen fundamental domain. The resulting spectrum is for the original Levi block since its truncation data already use based heights.
