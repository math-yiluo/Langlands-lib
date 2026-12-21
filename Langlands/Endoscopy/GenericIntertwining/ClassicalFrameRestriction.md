# Restricting a classical frame along a tower of fields

`ClassicalFrameRestrictionStatement` is the algebraic identification used with p-adic classical groups in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Proposition 1.7.2 and Appendix A.6, Lemma A.6.1. Real and complex operator identities are separate.

Let $B\to F\to K$ be a tower of fields. A frame over $K$ realizing a signed Levi over $F$ realizes it over $B$ as well. For every split central cocharacter, the resulting map on $B^\times$ agrees with the original evaluation after applying the map on units. In particular the two evaluations agree at $-1$.

Suppose the frame has the path property `Frame.Path` over $F$. Take two allowed relative signed transformations and actual lifts for them and their product with the prescribed pinned representatives. For any `LiftProduct` on those lifts, there is a `Correction` over $B$ using precisely that product. Thus the correction uses the chosen lifts and the same central discrepancy, identifies its inverse as the returning coroot sum evaluated at $-1$, and gives its square as one. The assertion presupposes actual lifts transporting the full Levis. It makes no claim that connected Levi transport alone provides those lifts.
