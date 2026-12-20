# Row data after the twisted Weyl action

`MatchedRowsStatement` describes a change of indices in the proof of
AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, §3.3, pp. 67–69, Lemma 3.4.1, pp. 69–70,
and Theorem 3.4.2, pp. 72–74. The output column of the middle rectangle
uses the permuted refinement. The right rectangle reads that column in
the original block order.

Let \(B\) be the outer shape, \(S\) the refinement by levels of the
strings and \(v\) their half-integral weights. For a permutation
\(\sigma\) from the reversed shape to \(B\), `Strings.Matches` requires
matching outer sizes and equality of widths at opposite weights. A level
occurs precisely when its width is positive. Reversing the inner list
and negating its weights therefore puts the matching levels in decreasing
order with the correct sizes. The first two conclusions identify the
whole refinement and its real weights after this operation and the outer
permutation.

Fix any inner blocks \(\delta\), outer blocks \(J\) and row maps \(q\).
`IsMatchedRows` describes the data \((\delta',J',q')\) at index \(i\)
by reading the pinned data at \(\sigma^{-1}i\). The pinned row maps use
the section formula in `IsPinnedRows`. The assertion gives existence
and, for every such realization, preservation of tempered rows, of the
unitarizable irreducible quotient property, and of rowwise surjectivity,
each under its own hypothesis.

`MatchedProjections` identifies the flattened inducing blocks and parameters
and asserts equality of the induced maps at outer parameter zero,
\[
 \operatorname{fromPermutedRows}(q^\theta,\sigma,0)
    =\operatorname{fromRows}(q',0).
\]
These are heterogeneous equalities because the two expressions have
different dependent indices before transport. The comparison uses
induction in stages on both sides. It is independent of any additional
choice of equivalences from the matched blocks to the original ones.
