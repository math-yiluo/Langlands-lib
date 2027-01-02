# Specializing matrix extensions to dual models

The theorem `Langlands.Endoscopy.Global.auxiliaryDualFibre` proves
`AuxiliaryDualFibreStatement`. It specializes two theorems from
`Langlands.Group.MatrixTorusExtension` using the same charts and lattice map.

* `uniqueness` shows that two continuous injective homomorphisms extending
  the indicated torus map and taking values in the larger matrix group
  differ by one inner conjugation there.
* `pinnedExtension` supplies an extension with its closed embedding,
  torus formula, central generation and compatibility up to inner action.
  In addition, for two pinned families whose actions agree on the image up
  to inner automorphisms from the source, it gives a single conjugation of
  the target family that makes the two actions agree exactly.

Both specializations use `ZDual.isChart`, finite freeness of cocharacters of
a split torus, and `ZDual.torus_surjective`, `ZDual.dual_roots_bijOn` and
`ZDual.dual_normalizers` for the lattice map coming from a z-extension.
For `rigidity`, compose the two homomorphisms with the subgroup inclusion
into the general linear group, and lift the resulting conjugacy back to the
dual subgroup. For `liftPinning`, `ZDual.intertwines_of_tori` first
gives intertwining by suitable lifts. Then `inner_action` and `pinned` give
the hypotheses for simultaneous conjugation of the target splitting.
Restrict the codomain of the closed embedding to the target dual group.
Finally `auxiliaryDualFibre` invokes `AuxiliaryDualFibre.of_matrix` with
`rigidity` and `liftPinning` to construct the common realization.

## How the two lifts fit together

`AuxiliaryDualProjection` gives the dual of the specified fibre product
an inclusion of the original dual group and a central projection killing
its image. `AuxiliaryDualSquare` makes each projection from the fibre
product a z-extension. For each of these extensions, `AuxiliaryDualBranch`
uses `liftPinning` to extend the map on dual tori. The comparison in
`AuxiliaryDualComparison` and the application of `rigidity` in
`AuxiliaryDualAlignment` let us conjugate each extension so that its
composite on the original dual group equals the fixed inclusion.

The conjugator for each target splitting factors as a central element
times an element of the fixed image. The latter suffices to intertwine
the actions and preserves normalization under the projection. The two
splittings can differ. `AuxiliaryDualChoices` and `AuxiliaryDualRechart`
allow both splittings and all three torus formulas to hold in a single
model with the same central projection. `AuxiliaryDualAssembly` then
applies `commonOfOnTori` to obtain `Common A B`, including both
restriction identities on the kernel tori.
