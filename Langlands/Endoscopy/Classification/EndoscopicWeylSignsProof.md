# Signed enumeration of ordered block splittings

`Langlands.Endoscopy.Classification.EndoscopicWeyl.signStatement` proves
`SignStatement` from `EndoscopicWeylSigns`. This is the finite coefficient
calculation in the block model of Hiraga (1.1) and Xu, Appendix A,
Proposition A.1. The proof uses a recursion on lists.

Fix positive lists \(b,c\). A merge records a sequence of pairs, taking
the next entry from either list or both and recording a zero for each side
that stays put. Write \(S(b,c)\) for the sum of \((-1)^{\ell(L)}\) over
the resulting lists \(L\) of pairs. The initial pairs \((x,0),(0,y),(x,y)\)
are distinct for positive \(x,y\), and prepending a pair changes the sign.
Thus `sum_merges` uses
\[
 S(x::b,y::c)=-S(b,y::c)-S(x::b,c)-S(b,c).
\]
There is one merge if either list is empty. Induction gives
\(S(b,c)=(-1)^{\ell(b)+\ell(c)}\).

The remaining steps identify this sum with the coefficient in `rows`.
`row_sum` expands the cardinality and groups the ambient index and the
label as a dependent pair. By `mem_splits` the ambient list is determined
by the label, by adding the entries in each pair. Forgetting the ambient
index therefore gives an injection, and `mem_merges_target` shows that
its image consists of merges. Conversely, `merges_spec` gives positivity
of the reconstructed blocks and recovers the two target lists. The sum
of the reconstructed blocks is the sum of the two list sums, so
`blocks_mem` uses \(r_++r_-\le r\) to place it in the ambient range.
This gives the inverse to the injection. Finally, adding within pairs
preserves the length, so `Finset.sum_bij` transports the sign unchanged.
