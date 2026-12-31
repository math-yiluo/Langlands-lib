# Torus coordinates on the even Borel Levi

`evenBorelTorus` maps a tuple of nonzero complex numbers to the diagonal
matrix with those entries followed by their inverses in reverse order.
`diagonal_mem_evenSO` gives membership in the group, and the support of the
diagonal matrix gives membership in the Levi. The map is continuous because
each entry is a coordinate or its inverse and matrix units embed in matrices.

`evenBorelTorus_entry` recovers every Levi element from its first \(m+1\)
diagonal entries. The Borel labels are distinct, so a Levi element \(g\)
is diagonal. Evaluating \(g^t Jg=J\) at a coordinate and its reversal gives
product one for that pair of diagonal entries. This determines all the other
entries, since the even-dimensional model has no fixed middle coordinate.
