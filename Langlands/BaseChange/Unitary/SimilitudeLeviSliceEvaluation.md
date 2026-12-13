# Spherical slices from an ambient normalization

`OrbitalSliceEvaluation` asserts that one choice of leading orbital measures gives both a specified partial orbital integral and a specified product of centralizer measures with a common scalar. The predicate is the local input for projecting a sum of orbital integrals onto the last factor.

`eq_prod_of_ambient_reference` takes a measure specified through its image under a measurable embedding. The transport of the reference measure splits after applying this embedding. Functoriality of pushforward and injectivity of pushforward by the embedding give the product formula inside the original group.

`orbitalSliceEvaluation_of_reference` applies that formula to a finite spherical expansion. Each double coset is assumed to split as a leading test times a last double coset. The leading evaluations supply one quotient measure and integrability for each leading test. By `orbitalSlice_sum` the resulting slice is the finite combination on the last group with coefficients multiplied by the leading orbital values. These are formal consequences of the Library's product measure and partial integration identities.
