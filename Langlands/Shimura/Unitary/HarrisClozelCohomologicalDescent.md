# The coefficient quantifier in unitary descent

`HasCohomologicalDescent C S T₀` is the archimedean clause of
`ClozelUnitaryDescentSupercuspidalStatement` for a fixed unitary
subrepresentation. For every strictly decreasing integral highest weight
of the infinitesimal character of the cuspidal realization and every Clozel
coefficient system of that weight, the subrepresentation contains an
irreducible Harish-Chandra module with nonzero relative tensor cohomology
in some degree.

## Reduction to one system

`exists_regularCoefficient` takes a regular highest weight hypothesis on the
cuspidal class and charts for the Harris CM section. It obtains a weight and
infinitesimal character on the realization and a Clozel coefficient system for
that weight. The proof applies `clozelRationalCoefficient` over the number
field given by that theorem, taking the identity as the field extension.

`hasCohomologicalDescent_of_one` only requires occurrence with nonzero
cohomology for one such choice. Irreducibility gives a nonzero vector in the
cuspidal realization. Applying `OperatorRealization.highestWeight_unique` to
this vector identifies the weight for any other choice. The intertwiner from
`HarrisSignatureCharts.exists_equiv_of_clozelCoefficient` respects both the
Lie algebra and the maximal compact subgroup. Hence
`HarishChandraPair.tensorCohomologyCoefficientEquiv` transports nonvanishing
while the proof reuses the same module, embedding and degree.

## Origin

This reduction combines the rational coefficient construction of
`HarrisTaylorCMClozelRationalCoefficientProof` with the uniqueness and
transport results of `HarrisClozelCoefficientTransport` and
`HarrisUnitaryCompactIntertwiner`.
