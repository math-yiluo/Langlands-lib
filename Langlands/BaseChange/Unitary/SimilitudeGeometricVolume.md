# Volumes in geometric trace terms

The common rational covolume used in the grouping of trace terms in Clozel, *The fundamental lemma for stable base change*, Duke Math. J. 61 (1990), (6.14) and (6.17), pp. 288–289, follows from transport of the centralizer Haar measure and the rational intersection. These lemmas apply to arbitrary twisted geometric terms with the stated topology and discreteness assumptions.

`transport_count_volume` restricts the group isomorphism to the two subgroups and induces a homeomorphism of their left quotients. Counting measure is preserved by the subgroup bijection. Thus `isCompatible_map_equiv` transports the Weil integral formula with its counting measure unchanged. The target subgroup is discrete, so its counting measure is finite on compact sets and positive on nonempty open sets. By `IsCompatible.unique` the transported measure equals the designated quotient measure. Taking the mass of the whole quotient gives the equality even for infinite volume.

`geometric_volume_eq_of_transport` applies this result to the rational intersections in the centralizers. The target centralizer is closed by continuity of the twist, and its rational intersection is discrete by restriction. `geometric_orbital_eq_of_centralizer_eq` applies the same uniqueness theorem to the orbital quotient when the ambient and centralizer measures agree.

`exists_geometricMeasures_of_orbital` keeps the supplied centralizer and orbital measures. It equips the discrete intersection with counting measure and obtains a compatible rational quotient measure by the quotient integral formula.

`weightedGeometricFibre_of_transport` combines these two uniqueness arguments with a `SimilitudeFibreWeight` identity to supply every clause of `SimilitudeWeightedGeometricFibre`. It takes the transport maps, normalization of the centralizer measures and any required orbital constancy as hypotheses.

`reference_volume_pos_finite` uses the positive quotient homeomorphism in the trace normalization. Compactness passes to the norm-one rational quotient and hence to the rational centralizer quotient by `compactSpace_twistedCentralizerQuotient`. Regularity gives finite mass there, and compatibility gives nonzero mass.
