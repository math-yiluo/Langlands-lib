# Integral compatibility for the inducing diagram

`CoverSphericalModel.IsKPSplitModel` specifies the data from a split cover used in comparing a spherical model with a parabolic presentation. It fixes the degree, uniformizer, projection, central inclusion, action of the coefficients, split level, upper unipotent lift and section on diagonal powers. The model `kpCoverSphericalModel` has these properties by construction and `range_kpSphericalIntegralLift`.

`KPLeviPresentation.CompatibleAtLevel` collects the level, block and diagonal clauses of `KPLeviPresentation.Compatible`. For the inducing diagram, `IsKPBlockLevelMap.compatibleAtLevel` derives them under Mezo's Assumption 1, the stated torus and skew identities, normalized splittings and preservation of the levels by the common power map. The models use the same coefficient character and uniformizer.

* If a pair maps to the ambient level, so does its Levi projection. The half modulus is therefore one. Removing the integral scalar part leaves a power tuple to which `IsKPBlockLevelMap.exists_ratios` applies. The block scalar parts are themselves integral, so the same ratios work for the original pair. Genuineness takes their product to one.
* To prescribe one compact component, lift the tuple with that component and identities elsewhere by `IsKPBlockLevelMap.lift_compact_tuple`.
* To prescribe an integral diagonal, restrict its entries to each block and lift the tuple of split block diagonals in the same way. The ambient projection reassembles the original diagonal by `leviEmbedding_restrict_diagonal`. Projection is injective on the split level, which identifies the lift itself.
