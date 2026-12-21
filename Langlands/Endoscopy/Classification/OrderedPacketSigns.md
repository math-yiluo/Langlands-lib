# Ordered Levi signs at packet representatives

`OrderedPacketSignsStatement` specializes the oriented coefficient formula
to the indices of `PacketTable.Transfers.choice` and transports it to
`PacketTable.Transfers.OrderedCuts`. It supplies the `rows.Signs` part of
`OrderedCuts.Inputs` for a relabelled system. Both factors retain the
order specified by the choice.

The signs are those of Hiraga, *On functoriality of Zelevinski involutions*
(2004), (1.1), in the split central dimension convention of Xu, *On
Mœglin's parametrization of Arthur packets for p-adic quasisplit Sp(N)
and SO(N)* (2017), Appendix A, Proposition A.1. The specialization uses
`EndoscopicOrientedSigns` and the standard degree of `Index`. The rank
parameters in `packetRows` are as follows.

| Index and component | Rank | Type D flag |
| --- | --- | --- |
| Odd special orthogonal or symplectic of rank \(n\) | \(n\) | false |
| Unitary of degree \(n\) | \(\lfloor n/2\rfloor\) | false |
| Split even orthogonal of degree \(2n\), inner | \(n\) | true |
| Nonsplit even orthogonal of degree \(2n\), inner | \(n-1\) | false |
| Even orthogonal of degree \(2n\), outer | \(n-1\) | false |

The ambient determinant class is detected by membership in `family.plus`.
The two factors use connected tests, so their component flags are always
inner. The rank loss in the last row records passage to fixed split
directions. Lists in all three indices use the reversed order of
`EndoscopicWeyl.Oriented`.

`InnerDiscriminants` is an explicit hypothesis at the representative.
For an inner even orthogonal comparison the two indices must be even
orthogonal, and their discriminant characters must multiply to the
ambient discriminant. This is the determinant condition for the ordered
orthogonal direct sum. No condition is imposed here on the other cases.
The rank bounds needed by `Oriented.SignStatement` then follow from
degree additivity, the dimension parity on the outer component and the
discriminant condition.

The first conclusion is the sign formula for `packetRows`. The second
uses `LeviSubdivision.Rows.Relabel`, which specifies bijections on the
ambient and two ordered factor parabolic types, and on each Weyl row.
They must preserve the target map and both dimension functions. This
gives the formula for the rows of the indicated `OrderedCuts`. The
statement does not construct such bijections for a given system of
orbital integrals or assert the discriminant condition for arbitrary
packet tables.
