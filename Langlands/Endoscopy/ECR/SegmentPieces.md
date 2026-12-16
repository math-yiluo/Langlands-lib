# Descending pieces of a symmetric segment Jacquet module

The one-step derivative in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix C.2–C.3, selects a prescribed outside type. To compute this selection for a single segment one needs the order of the factors. This module specializes `Classification.segmentQuotientJacquetFactors` to the symmetric Levi and retains actual irreducible representations in that order.

Let the segment start with $\rho$ of rank $r$ and have length $a$. Suppose $d>0$, $ar=d+m+d$ and the input is an irreducible quotient of the increasing segment induction. `SegmentModel.pieces` proves that its normalized Jacquet module in symmetric coordinates either vanishes or has a `SegmentPieces` description. In the latter case there are lengths $q,t$ with
$$
d=rq,\qquad m=rt,\qquad a=q+t+q.
$$
The outside product consists, in order, of a length $q$ quotient starting at $\nu^{q+t}\rho$ and a length $q$ quotient starting at $\rho$, where $\nu$ denotes the normalized absolute determinant. Between these lies a length $t$ quotient starting at $\nu^q\rho$ if the middle rank is positive. `emptyMiddle` is the trivial complex line for middle rank zero.

The proof first converts the ordered factors to admissible irreducibles using finite-length admissibility and retains their segment models. Cancellation of the positive integer $r$ identifies the two outside lengths. Evaluating the sums over earlier blocks gives the three starting exponents. Pulling the ordered equivalence back and composing with `tripleEquiv` or `doubleEquiv` gives an actual isomorphism to the grouped tensor. `SegmentPieces.toPair` forgets the segment information for use by the ordinary projection. The alternatives leave open whether the Jacquet module is nonzero at any particular admissible cut.
