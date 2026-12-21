# Construction of the smaller marked scalar data

In [the realization statement](GoodPartStar.md), smoothness of the binary inducing representation follows from smoothness of the two factors. The standard module uses the same argument after applying smoothness of the finite external product to the segment representations.

Rewrite the marked label by the occurrence correspondence. Compose its inclusion with [the one-block equivalence](OneBlock.md) and its projection with the inverse. Their composite is the identity. The chosen standard module supplies the ordered segments, parabolic, quotient and equality of kernels. Inflation with `PairedExtension.ind` gives the section models of both maps.

Construct `StarData` with these maps and the three actual packet members. For the ambient generator, the placement law identifies the inserted block and its two dimensions give the required product. The [smaller coordinates](GoodPartCoordinates.md) supply the residual index, parameter traces and remaining dimension tests. As only the inducing parameters were replaced, the Weil identifications and GL data supply the corresponding fields of `StarKeyData`. Finally apply [the character and germ comparison](GoodPartValuesProof.md) at these two realizations.

When the multisegment is the highly non-tempered one, substitute its defining equality. The same standard induction then gives the ordered parabolic of `HNTRealization`, with the identity equivalence on its section space. The assertions identifying its three inducing data hold by construction.
