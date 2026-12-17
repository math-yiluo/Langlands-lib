# Matched tensors with two auxiliary places

`KPTraceCoverData.AuxiliaryAssemblyStatement` concerns a prescribed finite set
of finite places and a local component at each of them, in rank at least two.
Start with tame factors off this set and the infinite places. At infinity
assume the local test and matching conditions, linear smoothness and the
covering convolution condition. Replace the prescribed finite factors using
`selectedLinear` and `selectedCover` from a family satisfying `ScaledPair`.

The family must include an integral pair at one place and have the
cuspidality flag set at another, distinct place. At a prescribed place
(which need not be distinct from these two) the linear test must have
regular semisimple powers and the covering test regular semisimple
projections on their respective nonzero sets. The result is `MatchedTensor`
for the prescribed and infinite places together, and `AuxiliaryConditions`
for the prescribed finite set.

The proof `auxiliaryAssembly` adapts the replacement argument of
`SelectedScales.fill`. Outside the prescribed finite set the factors are
unchanged. Within it, `SelectedAt` supplies local tests, local constancy and
matching of the central averages. Local constancy at the remaining finite
places follows from the scaled unit formulas. The second auxiliary factor
supplies cuspidality away from the removable one. `ScaledPair` ensures
selection after each removal there, and `selected_regular` gives the two
regularity conditions on the inserted factors.
