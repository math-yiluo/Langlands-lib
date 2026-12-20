# The rank correction in the mixed split

`MixedRankStatement` isolates the sign calculation for the comparison in
AGIKMS, Lemma 7.6.2 (p. 135), using the diagonal description of the sign
in Lemma 7.1.2 (pp. 120–121). The plus family consists of all entries of
`X` except the last. The minus family consists of the last entry alone.
Each sign is $(-1)$ to the number of dual pairs of infinitesimal
constituents, with conjugate duality when a quadratic lift is given.

`MixedRank.Diagonal` supplies weight strings for the whole family. Their
labels and lengths give `M.extend M.diagonal`, including multiplicities.
A distinguished string has the label and length of `M.gl` and its classes
are exactly those of the last entry. Only the total and this one entry
need to match at the level of infinitesimal classes. The Weil labels
embed into the irreducible basis and are self-dual for the chosen duality.
Equal labels have lengths of the same parity, and each odd string has its
label as its unique middle term.

Under these hypotheses the whole sign divided by the product of the plus
and minus signs equals `correction` at `M.gl` on this extended diagonal.
The reduction comes from counting the extra dual pairs created by joining
the two multisets. The parity of their number is detected by the middle
terms. The statement assumes the string decomposition and makes no claim
of existence for arbitrary Arthur families.
