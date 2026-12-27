# Restriction for a shortened pair at the split plane

`StarPairShorteningStatement` gives the restriction for the induction by the interiors of two equal blocks used in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §7.5 and Appendix C, Theorem C.4.4(1). The separate treatment of the plane comes from the boundary convention for `PacketTable.Presentation`. A line above the split even group of degree zero cannot be the first block of such a presentation.

Assume the local system satisfies `PacketInput` at a group $G$ and take the family spectrum of a good tempered occurrence in that family. The occurrence code is injective. The weight of a parameter is the sum of rank times length, and is assumed to give the standard degree on the table. For a label $\rho$ and length $d$, `StarPairShortening.Short` tests the induction operator $I$ on each family source whose degree plus $2\operatorname{rank}(\rho)(d-2)$ fits the degree of $G$, using truncated subtraction.

* For $d\le 2$ the insertion is empty and the corresponding column must be the identity column.
* For a positive interior of dimension one above the split even group of degree zero, `Plane` requires an occurrence on the split plane with parameter consisting of two copies of $(\rho,1)$. The sum of the images of the source occurrences must equal the unweighted sum of the target occurrences as vectors of natural multiplicities.
* In the other cases `Raise` requires an in-range presentation with the given residual key. Its `Data` consist of good tempered fibers, compatibility of labels on retained and inserted positions and actual induction multiplicities for $I$.

These conditions imply `InitialBounded.Within` for the shortened insertion. Each constituent belongs to the family and has the required augmented parameter and the original values at all old generators. The statement concerns restriction only, so the plane identity need not match individual occurrences or record signs.
