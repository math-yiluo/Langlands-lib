# Recovering each label from the character coefficients

`Langlands.Endoscopy.ScalarComparison.scalarComparison` proves both directions of
[`ScalarComparisonStatement`](ScalarComparisonStatement.md). This is the finite
coefficient argument in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Lemma 1.10.2, pp. 31–32 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The character expansions, linear independence, equality of multiplicities and
unit norm of the operator scalar on occupied classes enter as hypotheses of
this finite comparison.

Write $I_s=p^{-1}(s)$ and $J_s=q^{-1}(s)$ for the two fibres. The lemma
`groupByClass` uses `Fintype.sum_fiberwise` and distributes scalar multiplication
to collect all terms with the same character. The weight on $J_s$ is constant,
so the equality of fibre sizes gives
\[
  \sum_{j\in J_s} c_{q(j)} = |J_s|c_s = |I_s|c_s = \sum_{i\in I_s} c_s.
\]
Thus each occurrence contributes once, including repeated copies. If the two
expansions agree, cancel their common nonzero factor $d$. Linear independence
of the characters then gives $\sum_{i\in I_s} e_i=\sum_{i\in I_s}c_s$ for every $s$.

Fix an occurrence $i$ and take $s=p(i)$. Here $\lVert c_s\rVert=1$, so
`eq_of_unit_sum` can divide the coefficient identity by $c_s$. Each sign has
norm one. Hence each ratio $e_k/c_s$ on $I_s$ has norm one, and its real part
is at most one. The real parts sum to $|I_s|$, so `Finset.sum_eq_sum_iff_of_le`
forces every real part to equal one. The imaginary parts vanish by
`Complex.abs_re_eq_norm`. In particular $e_i/c_s=1$, giving $e_i=c_s$.
This argument never needs a norm condition on an empty fibre.

Conversely, if $e_i=c_{p(i)}$ for every occurrence, each summand on $I_s$
equals $c_s$. The grouped coefficients therefore agree by the same fibre count.
Summing against the characters and multiplying by $d$ gives the desired equality
of functions on the test set.
