# Matching for the paired extensions of a proper tempered Levi

`OrderedTemperedMatchingStatement` gives the simultaneous inputs to the signed extension comparison. The model is the defining identity of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §1.10 pp. 29–30. The proof of Lemma 6.3.1, pp. 106–107, separates residual transfer from the twisted GL calculation on product tests. Appendix D.2, pp. 181–182, motivates identifying the resulting operator in tempered induction. The statement derives a matching criterion for the Library's `PacketTable.Presentation`, whose GL labels are individually conjugate self-dual. Arbitrary inducing data without this presentation are outside its scope.

Use the ordered image and lifting statements and an `OrderedSwap.Parabolic` on a common field. This record contains the GL sources, signed lift formulas, residual transfer geometry and full orbital formulas with the defining paired normalization. The ordered shifts use one choice of reflections throughout. The Levi has at least one GL block. Both parameters are presented by the table and the ambient parameter is tempered.

At tempered keys of the residual group strictly smaller than the ambient group assume ECR2. For an even orthogonal residual group other than split $O(0)$ also assume multiplicity freeness and `OrderedSwap.Fibers`. These fibers specify the full labeling, the connected labels and how their fibers relate to determinant twists of representations. No ambient intertwining relation is a hypothesis.

The conclusions are as follows.

* For an even orthogonal ambient group the determinant vanishes on the central representative.
* Away from the split zero endpoint the ordered shift gives `ResidualComponent` at each residual representative, with the identity at zero. At the endpoint all shifts equal the identity. The residual product version of ECR2 holds in both cases.
* One descent of the GL twists respects all signed lifts, acts by involutive group automorphisms on the occurring blocks, and gives `LeviProduct.Matching` for every Weyl element and residual representative with the prescribed shift. The matching witnesses may vary with this pair. In particular the identity Weyl element with each residual basis vector and each good reflection with the zero residual vector use the same twists.

This conclusion supplies the matching input for extension comparison. Constructing the parabolic's orbital data and evaluating the normalized operator on a Whittaker functional are separate steps.
