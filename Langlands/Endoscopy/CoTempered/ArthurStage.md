# A stage of the regular Arthur operators

`ArthurStageStatement` concerns a direct presentation $D$ with $t+1$ blocks,
a presentation $I$ of the inner $t$ blocks, and a single outer block $O$.
Assume the blocks agree in order and all three presentations have
`Presentation.ArthurModels`. With the local compactness, nonarchimedean and
countability assumptions in the statement, a `Presentation.ArthurStage` gives
`Nonempty (StageMaps D I O)`.

For each residual class, the stage provides a product Levi view of the
induction through an outer GL factor and the group of the intermediate
packet. The inner flag quotient is compact. The direct inducing coordinates
agree pointwise with the given model, and the outer half modulus is trivial on
the moving subgroup. Each inner reflection comes with the geometric and
inducing comparison of `ArthurAction.Restriction` on that subgroup.

For every occurrence in the inner induction, the value space of the outer
induction is identified with the tensor product of the GL factor and the
intermediate representation. `Coordinates.Compatible` compares the parabolic
actions. `outerRead` transports the resulting linear map of inducing spaces
into Arthur coordinates. `ArthurAction.OuterGeometry` specifies the nested
subgroups, Weyl representatives and quotients, direction, measure and factor
compatibility, compact averaging on the coarser model and the extension
identity on these inducing vectors.

These hypotheses separate the regular coefficient comparisons from the
construction of the staged inclusion. The conclusion supplies faithful views
where each inner reflection acts on the second factor, and injective
intertwiners from the outer inductions into the direct one. They insert the
chosen summands in those views and intertwine the final reflection. The
statement concerns one cut of the ordered induction and assumes its specified
geometric comparison data.
