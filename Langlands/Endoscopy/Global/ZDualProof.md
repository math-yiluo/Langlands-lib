# Assembling a compatible dual realization

`Realization.zDual` proves [`Realization.ZDualStatement`](ZDual.md) by
applying `Realization.zDual_of_extension` to the
[matrix extension theorem](../../Group/MatrixTorusExtensionProof.md)
`Langlands.Group.MatrixTorusExtension.extension`. This supplies the
matrix inclusion needed in the construction for each given dual model.
The argument concerns the dual exact sequence and compatible action
used by Kottwitz–Shelstad, *Foundations of twisted endoscopy*, §2.2,
p. 21, in the discussion preceding Lemma 2.2.A.

`matrixInclusion_of_extension` fixes the maximal torus of the covering
group used to define its algebraic fundamental group. Factor its map to
the quotient through a maximal torus there. For these two tori
[`ZDualTori`](ZDualTori.md) gives surjectivity of the lattice map, the bijection of roots
on the dual side and the comparison of the two normalizers. The geometric
cocharacter lattices are finite free since the tori split over the
algebraic closure. `isChart` extracts the matrix group and diagonalization
hypotheses from each dual model. This allows the extension statement to
be applied to the two matrix groups. Its control of
conjugation, together with generation by the image and the centre, gives
the required lift of the action by [`intertwines_of_tori`](ZDualAction.md).

`of_matrixInclusions` assumes such matrix inclusions for the dual models.
Use quasi-splitness to choose the model with its splitting section from
[`ZDualPinning`](ZDualPinning.md). The chosen inclusion and this section
define a `ZPair.DualRealization` by [`ZDualKernel`](ZDualKernel.md).
Here the \(T_1\) hypothesis on the Weil group makes the fibre over the
identity closed, so the inclusion stays closed in the full pullback.
The two centre formulas follow by construction. The torus square for the matrix inclusion supplies the
torus compatibility in the Weil kernel. The section formula, compatibility
with the Galois action, new centre formula, torus square and pointwise
conjugation lifts give the central projection by
[`zDualProjection`](ZDualProjectionProof.md). Its dual-torus component
is trivial on the chosen section and on the included group. The lifts in
the datum are chosen separately for each Weil element.
