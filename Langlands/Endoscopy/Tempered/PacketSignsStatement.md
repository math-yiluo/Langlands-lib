# From multiplicity signs to packet coordinates

`PacketSignsStatement` compares two descriptions of a local component in a tempered comparison. On the globalization side, `Signs.Presentation` uses one bit per active multiplicity space. On the packet side, `Packet.GoodFamily` uses one bit per occurrence. The data `Signs.Classes` identify the isomorphism classes of occurrences with the active coordinates and give their dimensions and multiplicities.

The statement gives a linear injection from the presented group into `F.Full`, the quotient of occurrence vectors by equal-class relations and the central vector. Every raw sign vector has representatives on occurrences obtained by prescribing the sum in each class. All these representatives have the same required image in the quotient. When `B.special` holds, they belong to the determinant kernel `F.plus`. There is no such restriction for unrestricted unitary signs.

This is a derived compatibility result for the component presentations of §1.5 and the packet quotient at the start of §1.6. It accounts for the case where the central vector itself lies outside the determinant kernel. It assumes a matching of the classes and makes no claim to construct the underlying parameter or identify a centralizer.

## Source

* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §§1.5–1.6, component group presentations and the full packet quotient, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
