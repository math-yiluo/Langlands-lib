# Operator trace comparison for restricted tensors

`KPTraceCoverData.LocalMatching` collects the matching conditions on the
local central averages at selected finite places and at infinity, the
exceptional orbital vanishing at some finite place, and regular elliptic
support of the original factors at a common finite place. The vanishing
and support conditions can be imposed at different places.

`RealizesTensor.compare` compares the traces of the central cutoff averages
of the adelic tensors. It assumes the realization data, the tame unit
transfer and prescribed unit factors off the selected set, admissible
local tests on that set, local matching, compatible Haar measures and
cutoffs. Both operator traces must exist.

This is a consequence of `Cutoffs.compare`. The rational triviality needed
there follows from `RealizesTensor.rational`. The full central averages
match by `RealizesTensor.matched`. To check support before central averaging,
`TameOutside.assemble` supplies the restricted tensor conditions. Then
`kpTraceTensorFactors.supportAt` and `kpTraceTensorSupportAt.elliptic`
propagate the common local support through integration along the split
centre. This argument does not require any converse support assertion for
central averages.
