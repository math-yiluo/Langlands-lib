# Sector factorization in local coordinates

`HasKPTwistedSectorFactor` specifies a scalar for the weight on one summand as local tests vary at distinct places indexed by a finite type. The local groups used for the character distributions can be different presentations of the groups in the restricted product. A topological group isomorphism at each selected place pulls back the test before central averaging. All factors outside these places stay fixed. The reference central test can change as long as its character and measure stay the same.

`HasKPSectorWeights.exists_twisted_factor` derives this formula from `HasKPSectorWeights.exists_factor` for restricted families admitting full products. It assumes irreducible admissible isotypic models in the chosen coordinates. Each embedding into the global group is required to agree with the local embedding after the inverse change of coordinates.

The proof identifies the index type with the finite image of its injection into the places. It pulls the models back to that image and pushes the given local Haar measures along the inverse group isomorphisms. This preserves right invariance and makes the forward maps measure preserving. Isotypy transports by the embedding compatibility. `HasKPSectorWeights.reference` identifies the new reference data with the old for the purpose of computing the weights. Finally `Character.distribution_pullback` identifies each character with the one in the chosen coordinates, and reindexing the product gives the formula without a change of normalization.

As in the factorization in restricted product coordinates, the formula concerns existing weights. The scalar can be zero.
