# Reduction of the affine Springer fibre over a finite field

`SpringerGroundReductionStatement` treats the split case of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Proposition 3.2.1,
printed p. 40, for a disc parameter over the ground field. The group
has a split pinning over a finite field $k$ in good characteristic.
The characteristic map and Kostant section satisfy their comparison
hypotheses. The invariant $a$ over $k[[t]]$ is regular semisimple
on the punctured disc.

Forgetting the section gives a closed immersion on affine tests into
the affine Grassmannian. There is an exhaustion by projective stages
of finite type. For every presentation by finite type stages, the
reduction is represented over $k$ by a reduced scheme locally of finite
type. The condition `IndSchemePresentation.Reduction` describes its
image on all affine tests as the union of the reduced stages. Its
map to the affine Springer functor is bijective on every reduced
$k$-algebra, including field extensions.

The assertion for arbitrary finite type presentations and the explicit
comparison on reduced tests are consequences of the stage construction.
For projective presentations the statement also records separatedness
of the scheme representing the reduction, as in
`IndSchemePresentation.ProjectiveReductionStatement`.
