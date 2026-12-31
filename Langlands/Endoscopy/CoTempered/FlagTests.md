# The marked integral diagram in the scalar induction

This module joins the induced-module comparison of AGIKMS Theorem 6.5.1 to the scalar equation of Corollary 6.5.2. The marked realization is over the packet table on which the scalar induction is run.

`PacketSeries.Realization.bijective` uses the compact-subgroup evaluation to transport the maximal operator to the normalized operator of the block model. The latter, composed with the Levi extension, is the paired map. The normalized packet relations give bijectivity of this map. Pulling back through the source and translated coordinates gives bijectivity of the maximal operator on sections.

`PacketSeries.FlagInput` collects the six integrals, the two factorizations, packet realization, evaluations on tensor coordinates, regular presentations and comparison inputs, reordering and Jacquet data, GL models and residual action. `FlagInput.output` applies the integral specialization with the bijectivity just proved. `FlagInput.test` uses the scalar equation only after this step. `FlagAtKey` accommodates the equality of the extension fields in a general packet key, and `flagTests` uses the original binary operator of each selection.

`starFieldIntegralTests` applies `starFieldEquation` to each inducing occurrence. The domain and existence conclusions of the scalar induction allow the integral realization hypothesis to be used at exactly that selection. The resulting `HasStarTests` gives the distinguished action in any splitting when the ambient packet is multiplicity free. The field, row, deletion, packet normalization, residual multiplicity and integral inputs are hypotheses. In particular the theorem does not establish existence of `FlagInput` on all selections.
