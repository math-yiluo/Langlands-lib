# Hecke bounds for the power subgroup of an adelic KP factor

`IsGenuineFactor` concerns a homomorphism $j$ from the adelic KP cover to the group of an ambient action. Its image and centralizer generate the group, the action is strongly continuous along $j$, and the covering kernel acts through the prescribed character.

Suppose the ambient unitary action is irreducible on a nonzero Hilbert space and the covering degree is coprime to the rank. Then `powerHecke_of_factor` gives `HasPowerHeckeBounds` for the restriction along $j$ to the determinant-power subgroup.

1. Each local embedding generates the adelic cover together with its centralizer by `exists_eq_localCommutant_mul_localEmbedding`. This property is stable under composition. At a finite place, `traceLocalHomeomorph` gives split coordinates. The coefficient action in these coordinates follows from `traceLocalEquiv_embedding` and `twistedEmbedding_inl`.
2. `factor_place_bounds` applies `HasRestrictedCompressions.of_split` with the open determinant-power subgroup and the scalar corrections from `KPLeviLocalCorrection`. The extra place condition is tameness and openness of the lifted level. Under this condition `isCompact_kpLiftedLevel` gives compactness and `kpDiscreteSphericalLine` bounds the dimension of invariants of any genuine irreducible admissible model by one.
3. For a nonzero vector, continuity gives a neighborhood moving it by less than half its norm. `eventually_liftedLevel_mem` places the lifted levels inside this neighborhood at almost every place. The closed convex hull argument of `RestrictedFactor.fixed_of_small` gives nonzero invariants there. This proves `eventually_factor_fixed`.
4. Both parts of the extra place condition hold outside a finite set. The preceding results now give the two hypotheses of `powerHecke_of_places`.
