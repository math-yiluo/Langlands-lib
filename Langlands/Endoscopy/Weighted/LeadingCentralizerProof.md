# Compatible leading centralizers and orbit measures

`leadingCentralizer` applies `leadingCentralizer_of_pieces`. For the paired
maximal torus assertion, `facetMaxTorusOfComparison` uses `facetTameConjugacy`
over each field and `facetNormalizerComparison` in both field orders. The
two local fields may lie in independent universes.

The first change of apartment uses `facetRechart` to place the leading
inputs in charts with common transport. In each field `leadingSubsystem`
identifies the roots that survive in the centralizer.
`subsystemChart` and `subsystemTransportStatement` give the chart and
transport restrictions used in forming the centralizer and its Levi.
The second change takes place inside that Levi. Its inverse supplies the
pair of transporters in the centralizer Levis. In the forward direction,
`pairedTransportersRestrict` maps the pair into the orbit Levis, where
`pairedTransportersMul` composes it with the first pair in the original
Levis. `maxApartmentLevi` transfers maximality to each ambient centralizer,
so `facetSpecial` supplies one position that is special for both charts.
In each field `specialCovering` gives the Iwasawa decomposition with the
full fixer at this position, as required for the local parabolics.

The resulting squares enter `leadingCentralizer_of_squares`. In each field,
`stabilizer_match` identifies the stabilizers under inclusion. This makes
the inclusion a topological group isomorphism onto the original stabilizer.
`LeadingSquare.exists_measure` transports the original Haar measure along
the inverse isomorphism, preserves the compact subgroup normalization and
forms a quotient measure using the new model. `centralized` chooses these
measures, and `haar` gives equality after mapping the two stabilizer measures
into the ambient group.

The two applications of `aligned` include this equality together with the
orbit and constant central reduction conditions. They use
`leadingDiscriminant` to express the original discriminant factor as the
centralizer factor times the multiplier for the lost roots.
