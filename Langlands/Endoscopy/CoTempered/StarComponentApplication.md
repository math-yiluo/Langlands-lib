# The ordered scalar application with component temperedness

`StarComponentApplicationStatement` applies the packet induction of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Corollary 6.5.2 and §7, in the ordered realization with the component tempered packet theorem. It is an implication with the following inputs.

* `StarComponentLemmas` supplies restriction, the ordered swap and its geometry, field tests, component assembly and scalar reduction. The other implications in the statement concern normalization and orbital matching, odd powers and separation, packet steps and the initial comparison.
* The local system has packet and component tempered input, pairing bijections, the trivial endpoint and the standard range. The common field has row models for an assigned Aubert family satisfying the star and virtual relations. There is a spectral comparison in range and the label type is equinumerous with the Weil basis.
* On the restriction to the ambient degree, take ordered chart data and chart analysis. Given `StarComponentInputs` on that restriction, assume `StarSegmentModels` and the single marked diagram data `StarOneDiagram` for each realized one-factor presentation in range.

The conclusion on the original system is `StarDistinguishedAt` for every key in range and the scalar action `Scalar` at every co-tempered parameter of the ambient group. The diagram and model constructions remain separate hypotheses.
