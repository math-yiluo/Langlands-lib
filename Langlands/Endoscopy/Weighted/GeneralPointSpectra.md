# From counts in general position to generic spectra

`InvariantCut.GeneralCounts` specifies the input on a single Levi row.
Fix a face realizing the Levi, a finite abelian group of order $n$, a
class invariant, a character and a scale $b$. The normalized coefficient
is $c=b/\operatorname{covol}(\Lambda)$, where $\Lambda$ is the image of
the cocharacters in the relative face space. At every ambient parameter
in general position the input requires `TwistedPoints` for its projection
to that space. The trace of the chosen character must satisfy $H$. The
traces and groupoids may vary with the parameter.

`GeneralCounts.latticeSpectrum` assumes an invariant frame and integral
heights. The face admits a parabolic for basing the heights, and integrality
gives the required lattice membership at that parabolic. The lattice basis
from `ProjectedHeightLattice` gives discreteness. By `TruncationPosition`,
almost every parameter in the relative space lifts to one in general
position. Apply `TwistedPoints.spectrum` at such a lift to obtain the Fourier
equations and retain $H$ for the same trace. The result is `LatticeSpectrum`.
`GeneralCounts.genericSpectrum` then applies the passage to based heights
and a fundamental domain proved in `FaceLatticeSpectrum`.

`PeelBlocks.Cells.OpenCounts` uses this input at every original twist and
at every twist for each eligible node with the trivial datum. As in
`LeviSpectra`, $H$ requires the open realization with the indicated shifts
and the common fine trace data. Applying the one-row argument in each
invariant frame proves `OpenSpectra`. Finally `LocalFactor.openSpectra_of_counts`
uses the cells constructed in `PlaceChamberCells` and the integrality in
`IntegralPlaceProducts`. The geometric point counts and open realizations
remain hypotheses of this implication.
