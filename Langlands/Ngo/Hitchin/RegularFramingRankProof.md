# Proof of the rank correction at a regular marking

`regularFramingRank` lifts the geometric point of the parameter to both covers over the algebraically closed field. These lifts form a regular frame. `RegularTorusChart.splitIso` and the composition isomorphism for base change identify the actual marking group with the diagonalizable group of \(M\).

Choosing a basis of \(M\) identifies this group with a split torus. Its character lattice is isomorphic to \(M\), so its Lie dimension is the rank of \(M\). The smooth group has constant relative dimension by translation, and the Lie dimension computes this dimension.

For the forward direction `HasFramingProjection.ranks` gives the increase by the dimension of the marking group. Conversely, choose Chevalley ranks of the unframed model. The kernel of the projection is a pullback and has the projection's relative dimension. The étale map from the marking group to the kernel identifies that dimension with the lattice rank. Applying `framingRank` and cancelling this common summand recovers both unframed ranks. Finally `UnframedPicardRepresentation.transfer_ranks` transports the ranks between models of the same sheaf of classes.
