# Local character factors in fixed central sectors

`HasKPSectorFactor` fixes a summand, tests outside a finite set, local central averaging measures, Haar measures for the distributions, and admissible models on the finite set. It asserts a single formula for that summand in every family of sector weights obtained by patching in local central averages. Its weight is the product of the local character distributions on the unaveraged tests times a scalar independent of those tests.

`HasKPSectorWeights.exists_factor` derives this property from a family of sector weights, restrictedness of its tests, existence of full products for restricted families with the same characters, and irreducible isotypic models at the selected places. It uses the continuity, topology, measure and quotient hypotheses in its signature. The original family supplies the summand and its central action. Its original weight may vanish.

The proof derives `HasKPFullProducts.boundedPatches` by applying `isKPFullTest_centerAverage` on the finite set and retaining the eventual level condition off that set. The resulting full products act by bounded operators since the quotient action is isometric and has continuous orbits. The central action is trivial on the designated subgroup. Local isotypy gives separation of operators by occurrences as in `KPFixedCentreSectorNonzero`. These facts allow `HasKPBoundedPatches.exists_scalar` to be applied on the summand. The trace supplied by each patched family then has the required value.

This is a consequence of the cutoff and local trace identities. It neither asserts existence of every patched family of sector weights nor fixes the scalar's value.
