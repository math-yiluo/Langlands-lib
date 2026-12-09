# A completely metrizable space of fixed-level Kazhdan–Patterson sections

For a fixed inducing character, right subgroup and real growth exponent,
`Langlands.KazhdanPatterson.kpFixedLevelSectionSpace` is the submodule of the
uniform-growth space whose underlying functions belong to `kpEisensteinSections`.
The ambient space uses the trivial map from the rational subgroup. In the section
submodule, the rational torus invariance comes from `kpEisensteinSections`.
The map `kpFixedLevelSectionSpace.toLinearMap` gives the underlying sections,
and `kpFixedLevelSectionSpace.continuous_eval` gives continuity of each point
evaluation in the derivative topology.

At finite level, continuity, archimedean smoothness and finite level already follow
from the ambient space. The additional inducing character law, lifted unipotent
invariance and rational diagonal invariance are equalities of continuous functions
of the section variable. This makes the submodule closed by
`kpFixedLevelSectionSpace.isClosed`.

The archimedean enveloping algebra of `GL_r` has an exhaustive filtration with
finite-dimensional degree pieces. `exists_countable_enveloping_spanningFamily`
takes the union indexed by the degree of a basis for each piece and transports the
family to the enveloping algebra of the adelic group scheme by
`GeneralLinearGroupPoints.infiniteEnvelopingEquiv`. The countable derivative
coordinates then give complete metrizability of the ambient space, and the closed
submodule inherits it by `kpFixedLevelSectionSpace.isCompletelyMetrizableSpace`.
