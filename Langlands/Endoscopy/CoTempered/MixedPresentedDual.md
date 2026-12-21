# Terminal comparison in both product orders

`PresentedDual D A X i j` consists of an ordinary terminal identification
from $A$ to $X$ in degree $i$ and one from $X$ to $A$ in degree $j$, together
with `CuspidalAt` presentations at those degrees. The presentations allow
iteration of the opposite induction step of AGIKMS, Theorem B.2.3(5)
(arXiv:2410.13504v3, p. 159) in the argument of Proposition 4.5.2.

`dualPair` forgets the presentation data in positive rank. For irreducibles,
`ofIrreducible` obtains the reverse identification by involutivity.
`equiv` uses transport of the terminal quotient along an intertwining
equivalence on the source and composition on the target. `rankCast`
transports both representations along an equality of ranks.

`segment` pairs a segment head with its socle after a common real shift.
It uses `segmentConstituentRealTwistCompatibility` to place them on the
shifted segment, then uses `DualPair.segment` and the two cuspidal
presentations. The degree in both directions is the segment length
minus one.

`DualAt.productCast` assumes `TerminalProductStatement` and transports
the comparison from `DualAt.product` to any common ambient rank. Under
the same hypothesis `PresentedDual.product` applies it to $A\times B$
and then to $Y\times X$, where the two input comparisons pair $A$ with
$X$ and $B$ with $Y$. The resulting products have presentations by
`CuspidalAt.product`. Each degree is the sum of the corresponding two
degrees plus one. No irreducibility of the products is used.
