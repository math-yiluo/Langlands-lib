# Transporting a calibrated local comparison to concordance

`CalibratedLocalConcordanceTransportStatement` uses two continuous
multiplicative equivalences from the groups in `ConcordAt` to local
group models. They intertwine the identity and entrywise Galois twists
with the respective model twists. The model ambient measures are the
pushforwards and the model tests are the pullbacks along the inverse
equivalences.

At the selected pair of elements, suppose the calibration tests satisfy
`ConcordAt`. In the models assume that, for every pair of compatible
local measure packages with right Haar centralizer measures, equality of
the calibration orbital integrals implies equality of the second pair
of orbital integrals. Then the second pair satisfies `ConcordAt` in the
original groups.

The proof starts with arbitrary associated compatible measures in the
original groups. `twistedCentralizerEquiv` and
`twistedOrbitQuotientEquiv` transport these measures to the model
centralizers and quotients. `isCompatible_map_twistedOrbit` preserves
compatibility, and the change of variables in
`integrable_and_twistedOrbitalIntegral_map_equiv` identifies the model and
original orbital integrals. Applying the model implication between
these identifications gives the second equality for the supplied
associated measures. No notion of associated measure on the model
groups is needed.
