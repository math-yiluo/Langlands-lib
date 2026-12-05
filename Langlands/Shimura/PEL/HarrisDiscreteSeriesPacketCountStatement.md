# Cardinality of the Harris discrete-series packet

`HarrisDiscreteSeriesPacketCountStatement` assumes \(3\le n\) or a second
real place. Fix an irreducible complexified algebraic coefficient with
central character \(\chi\) on \(GG(\mathbb R)\) and a Haar measure \(\mu\)
on the norm-one slice. A packet member is an `IsPacketMember` at
\(\mu,\chi\), meaning an essentially discrete-series representation with
central character \(\chi^{-1}\) and the infinitesimal character of the
contragredient coefficient. For a finite family indexed by `Fin m` of
pairwise inequivalent packet members that represents every member up to
`RealRepresentation.IsEquivalent`, the statement gives \(m=n\).

Under the rank alternative every real point has positive multiplier.
Dividing out the positive split scalars leaves the product of unitary
groups of signature \((n-1,1)\) at the distinguished place and \((n,0)\)
at the other places. For the regular infinitesimal character coming from
the algebraic coefficient, the discrete-series parameter count at the
distinguished place is the Weyl-group index
\(\lvert S_n\rvert/\lvert S_{n-1}\rvert=n\). At each definite place the
two Weyl groups agree. The compact centres carry the prescribed
character, and the split character is restored by the action of the
positive real scalars. The count specializes Harish-Chandra's *Discrete
series for semisimple Lie groups. II. Explicit determination of the
characters*, Acta Math. 116 (1966), Theorems 15 and 16, pp. 94 and 96,
to the packet in Kottwitz, *On the \(\lambda\)-adic representations
associated to some simple Shimura varieties*, Invent. Math. 108 (1992),
pp. 657 and 659.
