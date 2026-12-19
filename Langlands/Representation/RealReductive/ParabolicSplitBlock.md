# Isolating one zero Levi block in a parabolic filtration

For a parabolic center projection $p$ satisfying the nilradical right ideal
congruence, `inducedBlockCharacter` is the composite of $p$, the zero Levi
specialization at $\nu+\rho$, and the zero Levi character $\gamma$.
In inner type, `mem_inducedBlock` puts the entire Harish-Chandra module of
normalized induction in this generalized block if the inducing module has
infinitesimal character $\gamma$. This follows from
`hasInfinitesimalCharacterOnHarishChandraModule_of_centerProjection` and
uniqueness of the Lie action on the smooth compact-finite vectors. Each
central element already acts by its specified scalar.

`CoefficientFiltration.isolatedCoefficient_of_uniqueBlock` concerns a finite
parabolic filtration with locally finite center action on each zero Levi
layer. Assume the zero Levi is of inner type. Fix an ambient character
$\chi$, a layer $i$ and a zero Levi character $\gamma$. Suppose every
nonzero generalized block of a layer inducing $\chi$ has index $i$ and
character $\gamma$. Assume the projection at $i$ lifts every vector from the
corresponding level. Then any zero Levi module equivalent to the generalized
$\gamma$-block of that layer, extended with the layer parameter, gives an
`IsolatedCoefficientSubquotient` at $\chi$.

The proof uses `layerModule` to write a layer as a Harish-Chandra module.
Compose the inverse of the given equivalence with inclusion of the block.
The resulting injection intertwines the parabolic coefficients since it
intertwines the zero Levi actions and therefore their enveloping algebra
actions. Expanding `centralSupportOver` as a sum, uniqueness makes every
summand on a different layer zero. On the chosen layer the support lies in
the image of the injection by surjectivity of the equivalence onto the
block. These are the support conditions of
`CoefficientFiltration.isolatedCoefficientSubquotient`.
