# Hilbert realization of the finite-dimensional lowest weight representation

`HilbertRepresentation.ofFiniteDimensionalAction` takes a complex
finite-dimensional inner product space with a linear group action whose orbit
maps are continuous. Each linear operator is bounded by finite dimensionality,
and joint continuity follows from the finite-dimensional action lemma
`CompactMaschke.continuous_apply_of_continuous`.

`exists_hilbertModelOfFiniteDimensionalAction` transports an irreducible
finite-dimensional representation to a Euclidean space by a basis. Orbit
continuity follows from continuity of the matrix coefficients of the coordinate
functionals. The derivative of the orbit map along each real exponential is
computed by the same coordinate functionals. Every vector is \(K\)-finite by
finite dimensionality and has continuous orbit maps for every iterated real Lie
derivative. Thus the Harish-Chandra space is the full carrier. The resulting
linear equivalence intertwines the compact group action by construction and the
complex Lie action by the real derivative identity and complex linearity.
Irreducibility follows by pulling an invariant subspace back along the
equivalence.

`exists_hilbertLowestWeightRepresentation` applies this construction to the
irreducible algebraic representation in
`exists_irreducibleLowestWeightRepresentation`. For the positive system
\(\Delta\) of a compact Cartan, the image of its nonzero lowest weight vector has
weight \(-2\rho\) and is killed by each negative root space, where \(\rho\) is
the half sum of the roots of \(\Delta\).
