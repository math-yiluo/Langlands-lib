# The external tensor and ordered product in degree one

`Langlands.KazhdanPatterson.orderOneProduct` proves `OrderOneProductStatement`
at the published field and carrier universes. For a nonempty ordered block
shape, each determinant is a first power. Thus `mem_coveredLeviPowerSubgroup_one`
supplies membership of every element of the covered Levi in its
blockwise determinant-power subgroup.

To compare actions on the tensor space, choose a tuple of block-cover elements
mapping to a given determinant-power element using the surjectivity of
`localAmbientPowerPresentation`. The presentation projects to the tuple's
block diagonal embedding. Its action on the tensor is the external action
of the tuple by `coveredLeviPowerTensor_projection`. Inverse projection in
each block recovers the original block-cover element, so the resulting tensor
map is the external tensor map of the ordinary block actions.

The nonzero intertwiner from the metaplectic tensor criterion therefore
intertwines the ordinary actions on the full product Levi. The ordinary tensor
is irreducible by `FiniteTensor.isIrreducible_external`. For each factor,
sigma compactness gives countable rank and `countableDimensionalSchur` gives
scalar endomorphisms. Irreducibility of the other endpoint is transported from
the given covered Levi representation along the Levi equivalence. The nonzero
intertwiner is bijective by irreducibility. The induction comparison applies
the component of `orderOneParabolicFunctors` and then induces this tensor
isomorphism in the same block order.

This is the degree-one specialization of Kaplan, Lapid and Zou,
*Classification of irreducible representations of metaplectic covers of the
general linear group over a non-archimedean local field*, §4 and equation
(4.8) for the determinant-power restriction and tensor criterion, and §§5.1–5.2
for normalized induction and the product. The retained journal PDF is
`kaplan-lapid-zou-2023-classification`, SHA-256
`5441db142174fa200d1f75497283923a5f3121b9f900e537d18e4867d760c9d6`, PDF pp. 20–29.
[DOI 10.1090/ert/659](https://doi.org/10.1090/ert/659)
