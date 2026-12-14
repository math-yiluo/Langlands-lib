# Integrated right actions under regrouping

`divisionRealBaseHaar` is the pushforward of the CM adelic Haar measure by `divisionRealBaseAdelicEquiv`. For this measure, `divisionRealBaseHaar_integrable` and `divisionRealBase_integrated` identify integrability and the bounded integrated operator with their CM versions for the pulled-back function. The operator identity follows pointwise by the change of variables for a measurable embedding and the inverse identities of the equivalence.

When the canonical CM quotient is compact, `divisionCanonicalIntegrated_compact` gives compactness of the integrated operator for a compactly supported continuous test. `divisionRealBaseRightAction_compact` gives the same conclusion for the regrouped action with the default Haar measure of the group over the totally real subfield.

## Origin

The CM argument applies `compactQuotientIntegratedHilbertSchmidt` to the canonical rational subgroup and quotient measure, using the same measure compatibility and right translation formula as `canonicalCompactL2Decomposition`. The result follows from `hilbertSchmidtCompact`. For the regrouped group the pulled-back test retains compact support because the equivalence is a homeomorphism. The default Haar measure is a scalar multiple of `divisionRealBaseHaar`, so the corresponding operator is a scalar multiple of the compact CM operator.
