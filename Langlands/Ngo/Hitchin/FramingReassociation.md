# Reassociating the family for a framed bundle

The comparison of framed and unframed classes for Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §§4.9 and 5.6, uses two ways
of pulling the group back to a test. The unframed model first forms
the curve over the geometric field, then changes base to the test.
The rigidified model pulls back the coefficient group along the test
parameter on the curve.

`curveIso` identifies the two curve families by the pullback square
for the test projection. Reindexing along an isomorphism is an
equivalence by the identity and composition isomorphisms for torsors.
Transporting the group by its pullback comparison is also an equivalence.
This proves `onFramedTest_equiv`.

For a map of tests, `compare_groups` checks compatibility of the group
isomorphisms by composing with the pullback projections. Transport of
torsors commutes with pullback and successive transports compose.
`restrictIso` combines these comparisons with naturality of `curveIso`
to identify the two restrictions. `product` pulls back a contracted
product and transports both factors and its output through the same
group isomorphisms.
