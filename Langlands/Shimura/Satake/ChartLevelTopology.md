# Openness of the level of an unramified chart

`chartLevel_isOpen` shows that the chart level is open in the canonical topology of the
local similitude group. `chartOpenLevel` packages the same subgroup as an `OpenSubgroup`
for constructing smooth vectors.

The scalar map into the product of matrix algebras is continuous. In each factor it is the
continuous map from the rational completion to the place completion, followed by the
scalar-matrix map. This makes the chart ring isomorphism continuous from the tensor product's
module topology by `IsModuleTopology.continuous_of_ringHom`. The integral matrices form an
open set because the rings of integers are open and there are finitely many places and
matrix entries. The unit topology makes the projections to the underlying element and its
inverse continuous. The chart level is the intersection of the inverse images of the open
set of integral matrices under these two coordinate maps.

This is a topological consequence of the definition of `UnramifiedChart.level` in
`Langlands.Shimura.Unitary.KottwitzChart` and the scalar compatibility `chartEquiv_algebraMap`
in `Langlands.Shimura.Unitary.KottwitzPrincipalSeries`.
