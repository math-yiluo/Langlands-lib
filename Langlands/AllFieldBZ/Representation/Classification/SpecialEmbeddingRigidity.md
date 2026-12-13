# Rigidity by an inequality for reversed words

This is a combinatorial consequence of `score_down` and `sum_down`. Suppose two ordered products admit shuffles in both directions. The shuffles need not be inverses. The theorem `rigid` proves equality of the multisets of segments.

For a position \(p\) in the first product let \(x_p\) be the score of its member and \(a_p\) the mean of its segment. Define \(E_d=\sum_p a_p^2\), counting every member. Summation over each segment gives \(E_d=\sum_p x_p a_p\). Given a shuffle to the second product, pull back its means to numbers \(b_p\). Preservation of the member gives \(E_e=\sum_p x_p b_p\).

Within each source segment, \(x_p\) increases and \(b_p\) weakly decreases. Mathlib's reversed Chebyshev inequality `Antivary.card_mul_sum_le_sum_mul_sum` gives \(\sum x_p b_p\leq\sum a_p b_p\) on this segment. Summing and expanding the squares yields

\[
 E_e+\sum_p(a_p-b_p)^2\leq E_d.
\]

The reverse shuffle gives \(E_d\leq E_e\). Consequently every square vanishes. The two products have the same multiset `tags` of pairs consisting of the mean and the cuspidal member.

To recover the segments, choose a segment \(\Delta\) with maximal base score among both multisets. Its pair \((a(\Delta),\Delta_0)\) occurs on the other side. There it comes from a segment \(\Gamma\) containing \(\Delta_0\). Since the logarithm of the uniformizer modulus is negative, a positive member index would give \(\Gamma\) a strictly larger base score. The bases therefore agree. Equality of means now implies equality of lengths. Cancel the common segment's contribution to `tags` and use strong induction on the first multiset. The argument counts repeated segments individually.
