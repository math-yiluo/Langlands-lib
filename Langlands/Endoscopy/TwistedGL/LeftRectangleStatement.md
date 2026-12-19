# Both squares with pinned pullback

`LeftRectangleStatement` is the left rectangle in the enhanced diagram of
AGIKMS, Theorem 3.4.2, pp. 71–72. It works with the row images of §3.3.
Each row consists of irreducible admissible tempered blocks with weakly
decreasing real exponents. Assume a normalized presentation of each row
reversal regular at these exponents, and a normalized reordering value
\(A\) from the second list to the first. The field involution is continuous
and fixes the additive character. All normalizations use its self-dual measure.
The permutation \(r\) reading off the second list may be arbitrary subject
to existence of the value. The order of §3.3 is `Strings.secondOrder`.

Write \(q\) for `rowQuotient` at zero outer shift and \(j\) for
`rowEmbedding` there. The first column is \(A\) followed by \(q\), so its
composite is `langlandsProjection` by definition. The uncut row operator
is \(jq\) for the block diagonal permutation \(\sigma\) of all the reversals.
Let \(P_2,P_1,P,P_3\) be the pointwise pinned pullbacks on the second
list, the first list, the induction of the images and the full target
of \(j\), respectively. `PinnedPullback.transport` gives the embedding
\(j_\theta=P_3jP^{-1}\) between the two pulled-back models.

`LeftRectangle` specifies the arrows of the second column by their
normalizations. The upper arrow \(A_\theta\) is the normalized value for
the reflected permutation \(\theta(r)\). The lower arrow \(q_\theta\)
takes values in the pulled-back induction of the images and is determined
by requiring \(j_\theta q_\theta\) to be the normalized value for
\(\theta(\sigma)\). `IsNormalizedTo` uses equality of inducing data to
identify the targets. The statement asserts existence and uniqueness of
each arrow, injectivity of \(j_\theta\), surjectivity of \(q_\theta\), and
all three equations
\[
 A_\theta P_2=P_1 A,\qquad q_\theta P_1=Pq,\qquad
 q_\theta A_\theta P_2=PqA
\]
on sections.

The image formulation comes from applying pinned transport to the full
operators \(A\) and \(jq\). The second transported operator has image in
\(j_\theta\) by its evaluation on \(P_1 f\). Injectivity of \(j_\theta\)
then permits the second square to be read on the quotient. This explains
why the normalization condition is imposed after the embedding.
