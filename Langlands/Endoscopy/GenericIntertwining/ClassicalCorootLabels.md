# Standard weight labels of a classical coroot fibre

`ClassicalCorootLabelsStatement` is a root-system calculation for the p-adic application of AGIKMS v3, §1.7, Proposition 1.7.2 and Appendix A.6, Lemma A.6.1. The archimedean application is separate. The calculation uses the absolute coroot lists in `ClassicalTits.positive` and the split central restriction of `ClassicalWeight`.

Take a standard Levi of kind `odd`, `symplectic` or `even`. `ArtinBlocks.standardLines L χ` consists of the signed coordinate vectors restricting to $\chi$, together with zero when $\chi=0$ and the dual standard representation is odd orthogonal. For every positive restricted coroot $\beta$, the statement gives two restricted standard weights $\chi,\chi'$ with $\beta=\chi-\chi'$. The first comes from a coordinate of strictly positive Levi level. The conclusion also records that $\beta$ is nonzero and belongs to `restrictedCoroots`.

The positive absolute coroots restricting to $\beta$ have the following exact labelling.

* If $\chi'\ne-\chi$, take all differences of the two standard fibres. Each positive absolute coroot in the fibre occurs once.
* If $\chi'=-\chi$, take unordered pairs in the first standard fibre and add the two vectors. Repetition is allowed only in kind `odd`, when the dual is symplectic. Equality of sums in this fibre determines both summands up to interchange even when repetitions are considered.

These are the hypotheses `DifferenceLabels` and `SquareLabels` of `PadicBlockWeightsStatement`. The conclusion concerns the split centre and absolute coroots. It does not identify the action of a nontrivial pinned diagram on a Weil representation.
