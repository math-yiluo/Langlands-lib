# Scalar integration in homogeneous coordinates

In the product comparison of AGIKMS v3, §§2.1–2.3, `IntegralStep` records a single factorization with the relative positions, block pairings, membership of the second representative in the compact, smoothness and three integral formulas. `CompactModel.IntegralLift.Integrates` uses a product of one specified additive Haar measure in the homogeneous coordinates of the lift. No labeling of coordinates is needed to formulate these hypotheses.

`countedEntries_iff` identifies that integral formula with the corresponding formula in root entries for any grouping of the right size. The reindexing equivalence on functions preserves the finite product measure. The smooth weak integral then transforms by the measurable equivalence. `Positions.torus_data` obtains the required torus conditions from the given positions, normalizer and Levi correction.

Given the total count at the previous inversion set and the count at the new label, `IntegralStep.entryStep` uses dimension additivity to obtain the count at the union. It converts the three integrals into a single `EntryStep`. This proof holds for the stated scalar Haar measure without assuming unit mass of the ring of integers. The three analytic formulas remain inputs.
