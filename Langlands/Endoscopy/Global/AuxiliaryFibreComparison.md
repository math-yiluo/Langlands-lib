# Comparison on the designated components

The auxiliary comparison of Arthur, *A stable trace formula I*, §6,
pp. 82–83, uses the fibre product of the two extensions. This module
separates the comparison on the designated groups from the choice of
global inner families. It uses the matrix data `AuxiliaryDualFibre.Common`
as an input.

`Arrow X A` records a map over the realizing group, a compatible map of
the kernels and the standard L-map in the opposite direction. It retains
the splitting and duality conditions, the kernel projection identity and
a continuous central cocycle comparing the embeddings. `Refines X A B`
asks for two such arrows, a pullback square on groups and trivial first
cocycle. `Lift.Inertia` is the final clause of `IsUnramifiedAt`.

`Common.lift` composes the first embedding with the first standard L-map.
The proof of `Common.refines` uses the geometric and kernel identities
from `AuxiliaryFibreProduct`. On the left it uses the constant cocycle
with value \(1\). On the right `CompatibleLifts.ratio` supplies the
cocycle comparing the two embeddings in the common L-group, in the
direction from the second to the first.

For `Common.inertia` take one lift of an inertia element for each of
the two embeddings. They have the same Weil coordinate. The lemma
`CompatibleLifts.trivial_conjugation` then gives trivial conjugation
on the new dual group by the image of the first lift. The proof uses
`dual_weilPullback` to identify the dual groups in their two forms.

`extensionOf` and `liftOf` take the designated z-extension and dual
data from an attached datum. `Refines.parameter` pulls the first
continuous torus cocycle back along the first map of kernels. Triviality
of the first ratio gives equality of the two relevant embeddings, so
the kernel projection identity proves that this parameter is the
projection of the new embedding. It therefore gives the input for
the character convention of §4, p. 58.

Finally `Arrow.toHom` uses centrality of the cocycle values and
`center_weilPullback` to recover pointwise centrality in the Galois
model. `Refines.comparison` packages the two arrows with their original
pullback square and first ratio as an `Attached.FibreComparison`.
