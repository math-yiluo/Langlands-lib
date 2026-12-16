# Selected finite pairs with corrected outside units

`KPTraceCoverData.CorrectedPlaces.Selected` combines the selected local tests
at the prescribed finite places $S_0$ with the scaled ordinary and modified
covering units at the remaining finite places. Both distinguished places
belong to $S_0$. At infinity it requires local test functions, matching after
central averaging, smoothness on the ordinary side and convolution
factorizations on the covering side.

This generalizes `SelectedTensor` by using the coordinate changes of
`CorrectedPlaces`. `RealizesTensor.assembleCorrected` gives the three
hypotheses of matching and regularity used in `RealizesTensor.isolateCorrected`
when the ordinary realization with the specified central character has a
spherical vector at each place outside $S_0$. Indeed `linear_unramified`
handles the ordinary character everywhere outside $S_0$. Beyond the larger
finite set $T_0$ the coordinate changes are trivial, so
`correctedCoverUnit_trivial` and `RealizesTensor.tameOutside` supply the
common tail. Within $T_0$ but outside $S_0$, `localTest_corrected` gives the
local test conditions. The changed units are locally constant by continuity
of the inverse coordinate changes. The supercuspidal and elliptic properties
come directly from the two distinguished factors.

`linearBackground` and `CorrectedPlaces.coverBackground` preserve the inputs
at infinity and install the prescribed units outside $S_0$.
`SelectedScales.fillCorrected` replaces their factors on $S_0$ by the scaled
factors of any family of comparison pairs with elliptic support. The same
scales, infinite tests and outside corrections work for all these families.
The proof uses `replaceFinite` coordinatewise and the defining property of
`SelectedScales`.
