# The split binary centralizer and its component group

The final paragraph of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix E.1, pp. 196–197, passes from the full and special centralizers to their component groups. In the split binary case the special centralizer can be the whole complex torus. This module isolates that case in the matrix coordinates of `EvenOrthogonal`. It uses a section with trivial discriminant action over an arbitrary source group, which includes the split real Weil setting.

## The statement

For an outer-stable section, `SplitBinaryCentralizerStatement` says that the standard representation in split coordinates is a pair of identical copies of a character whose square is trivial. The full and special centralizers are the whole corresponding orthogonal groups. In particular the special centralizer is infinite. The full centralizer maps onto the full packet quotient with kernel the special group. This kernel is characterized by membership of the split matrix in the connected component of the identity in the matrix image of the full centralizer. Connectedness here is for the usual topology on the complex matrix entries.

`binaryFamily` is `Packet.Examples.twoOdd 0`, with the two lines in one isomorphism class. `binaryProjection` applies the component map to the centralizer element, converts signs to parity, and inverts the bijective `evenProjection` on this family. The connected packet quotient is asserted to be trivial. Thus this calculation concerns the finite component groups even though the centralizers themselves are infinite. It does not construct a packet or prove character transfer.

## Proofs in this module

* `binarySigns` compares the two finite sign groups by cases. `binary_det` and `binary_even` evaluate the additive determinant on the two coordinates and their common scalar.
* `binary_bijective` proves injectivity by lifting a vector in the kernel to its two coordinates. They agree modulo two, so the vector is a multiple of the common scalar, which dies in the packet quotient. Surjectivity follows from `Packet.evenComparison` and the odd dimension of either line.
* `split_binary_stable` uses `EvenOrthogonal.binary` to identify the dual special group with the complex units and its outer action with inversion. The special group commutes, and the section has trivial discriminant action. Cancellation in the intertwining relation therefore gives equality with the inverse. Conversely the identity intertwines when the squares are trivial.
* `binary_connected` identifies the split matrix image of the special group with the range of `binaryDiagonal` on the complex units, by the same torus identification. Entries of the diagonal matrix are continuous, so this range is connected.

The combined centralizer and component assertion is stated here. For the reverse inclusion of the identity component in the determinant kernel, the determinant is continuous and takes only the two values `1` and `-1` on the full group.
