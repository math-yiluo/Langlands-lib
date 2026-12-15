# Holomorphy and nonvanishing for Speh blocks

For any permutation of p-adic Speh blocks, the normalized intertwining
operator is holomorphic and every normalized value is nonzero at parameters
satisfying
\(\operatorname{Re}(t_k-t_l)>-1\) for each \(k<l\).

First `squareIntegrableSegmentDiagramReduction` combines the normalized
cocycle law, tempered holomorphy, the exchange theorem for unlinked pairs
and the Langlands quotient image theorem. This gives the diagram of
Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §I.8, Lemma (ii),
for segments of square-integrable representations.

Then `spehBlockHolomorphy_of_squareIntegrableSegmentDiagram` applies the
Langlands quotient image theorem to each centered segment. Its internal
reversal has image isomorphic to the given Speh block. Inducing these
inclusions identifies the induced Speh representation with the image on
which the diagram gives holomorphy and nonvanishing. The comparison with
the normalized operator on the Speh blocks gives both conclusions of the
Speh case of Proposition I.10.
