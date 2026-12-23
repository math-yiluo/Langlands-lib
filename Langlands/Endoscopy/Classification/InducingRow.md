# Connected occurrences for the inducing data

`PacketTable.InducingRow` puts the bounded classical factor of a Levi on the distinguished subgroup of the packet group. It uses the actual [local models](LocalPackets.md) and [connected component presentation](../Generic/Connected.md). Every output index has a selected full occurrence and an admissible irreducible constituent of its restriction. The constituent must embed into the restriction of every label above this index.

* `wholeRow` uses all occurrences when the distinguished subgroup is the whole group. `LocalGroup.wholeMember` pulls the original model back along the inclusion, which is then an equivalence. For groups other than even orthogonal, `ofConnected` uses the identity map on component groups under the determinant condition in the symplectic case.
* `ofEven` uses the [determinant fibres](ConnectedFibres.md) and representatives satisfying [connected restriction](ConnectedRestriction.md). The labels in a fibre are distinct and form exactly one determinant orbit. Several fibres may give the same orbit. No assertion about the choice of connected representative is needed for the definition.

`labels` gives the connected pairing by restriction at the selected occurrence. Compatibility makes the value the same on the entire fibre. `arthur` lifts the distinguished class through the connected presentation. `shifted` identifies the shifted evaluation with the full sign at the sum of representatives, and `signs` transfers the sign condition from the bounded packet.

This is an internal construction for applying the Levi prescription of Arthur, *The Endoscopic Classification of Representations*, §1.5, pp. 43–45, and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, §2.5, pp. 32–33, to the full-group convention in AGIKMS (arXiv:2410.13504), Remark 1.6.2. The data keep one connected representative per occurrence. Comparing induced outer orbits requires additional equivariance.
