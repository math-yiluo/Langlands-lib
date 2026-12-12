# The adelic Whittaker test tensor

Kazhdan and Patterson use a restricted tensor of local test sections in the
rank-two Whittaker calculation (*Metaplectic forms*, §II.3, pp. 129–134).
`gaussWhittakerTensorPlaces` is the union of the finite conductor set and the
infinite places. Each local factor outside this union is the normalized spherical
vector for the local inducing character.

At a finite place in the conductor set, the depth ideal is the inverse image of
an open additive lattice in the finite completion. The principal congruence
group is open, and its split lift is open in the cover by the local power map.
This gives the finite level of the restricted tensor. The complex factors give
smooth archimedean slices by `gaussComplexTestVector_hasSmoothSlice`.

`exists_gaussWhittakerTestTensor` combines these factors at the initial inducing
character. It identifies the finite factors with the Whittaker test family and
specifies the complex factors. The local left laws give the adelic torus and
upper unipotent laws of `borelInducedFunctions`, and the normalized restricted
product is spherical outside `gaussWhittakerTensorPlaces`.
