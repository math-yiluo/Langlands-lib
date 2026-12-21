# The supported identity from a connected projection

`ProjectedData` collects the hypotheses for applying the connected comparison of AGIKMS Theorem D.2.1 and Remark D.2.2 to a `TablePlace`. Its only constructor takes the following data for the same table row.

* The classical Levi comparison includes the strictly smaller residual relations, the product identity, the Jacquet constraints on the paired operators, the splitting and the genericity hypotheses for the selected family. The product of the two endoscopic packets has characters of weight one and the specified genericity for every datum used in the test comparison.
* A regular test comparison and compatibility with averaging are given for the source and both target factors. The full packets at the chosen data agree with the ordered endoscopic packets. The selected operator family admits `SourceSelection` with copy number equal to the source index.
* The row presents its parameter, the normalizer lift belongs to the identity component and the averaging automorphism is involutive. The globalization includes the sign and localization data in `ProjectedWeakWithCompanionsStatement`, allowing either an ordinary case or a companion case. At the distinguished place `ProjectedAt` uses transfer normalization one.

`ProjectedSupportStatement` gives `InducedLabels.Supported` for this word. For every allowed packet test and every pair of matching endoscopic tests, the endoscopic value equals the ambient operator sum, including its index denominator. Constructing the input data for particular groups is separate. In the even orthogonal case the hypothesis on the lift is essential to this application, which does not cover a lift in the other component.
