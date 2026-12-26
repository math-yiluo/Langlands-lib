# Co-tempered relations from the tempered rows over a local field

This is a conditional assembly on one system for the local Weil group of
a $p$-adic field. It implements the induction ranges of Atobe–Gan–Ichino–
Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered
A-packets*, arXiv:2410.13504v3, Hypotheses 1.10.4 and 5.1.1, and the
passage from the two parts of Theorem 1.10.5 to Corollary 1.10.7. The
criterion for temperedness of packet members is the
[component criterion](ComponentSystem.md), including the binary case.

Fix the original system $L$ with the point normalization of matching, and
use its [row normalization](LocalAubertRange.md) in the induction. For a
target $G$, take the full conclusions `Below` at strictly smaller standard
degrees. Assume [p-adic tempered rows](BinaryRows.md) in every degree up
to and including the degree of $G$. In particular the rows at that degree
supply the restricted comparison from strictly smaller conclusions.

`PadicCoPrinciples` collects the binary comparison, the tempered row
principles, the ordered generator principles, the principal reduction and
the ordered Aubert comparison. `PadicCoRows` supplies the following data.

* Bijective tempered pairings and the additional [determinant data](../Tempered/ComponentGeneratorRows.md)
  through this degree, with the endpoint condition for all the tables.
* Spanning by overlap tests in the coefficient field of $G$.
* A field identification and one family of Aubert rows with
  [stage geometry](LocalAubertGeometry.md), the packet prescription outside
  the tempered intersection in the target table, and the
  [splittings and towers](ComponentCoStage.md) for the same family.

`PadicCoPrinciples.earlyRows` uses the binary comparison to obtain the
three tempered row alternatives through the given degree.
`PadicCoPrinciples.co` derives the generator tests by induction from
these rows. It applies `coStage_of_letters` using
[`componentScalarReduction`](../CoTempered/ComponentScalarReductionProof.md)
to process the towers. The early rows also supply the packet hypothesis,
the proper Levi packets and the component version of Hypothesis 5.1.1.
Finally [componentBridge](ComponentBridge.md) gives separation and the
distributional identity. The trivial endpoint condition permits conversion
of both the packet hypothesis and the co-tempered conclusions to subgroup
indices. No unitarity or final spectral comparison at $G$ is used. The
comparison principles and the geometric and spectral data above remain
hypotheses.
