# Specialized Weyl matrices in the cyclic Steinberg trace

`Langlands.BaseChange.CyclicSteinbergTraceMatricesStatement` proves equality of
the finite diagonal sums used in Waldspurger V.6. A coefficient \(c_y\) is
a function of the inducing tuple for every Weyl element \(y\). A Weyl
element \(p\) acts on such functions by substituting the tuple with
coordinates \(X_{p(i)}\). Evaluation at the tuple in
`CyclicSteinbergParameters` is denoted by \(\operatorname{ev}\).

For Weyl elements \(p,t\), `coefficientMatrix` has entry
\(\operatorname{ev}(t^{-1}\cdot c_{pt^{-1}})\) in row \(p\) and column \(t\).
In the source this comes from the right-coefficient expansion
\(\sum_y\tau_y c_y\) acting on \(\tau_t\). The parahoric matrix uses one
common right coefficient \(x\) on the Levi Weyl subgroup \(W_L\) and zero
elsewhere. In `mul_parahoricMatrix_apply`, reindexing the matrix product by
right multiplication by \(t\) expresses each entry as a sum over \(W_L\).
For a diagonal pair \(p=wu\) and \(t=wua\), the resulting term for
\(z\in W_L\) equals the unique term indexed by \(y\) with \(yzt=p\).
The theorem `mul_parahoricMatrix_diagonal` applies
`diagonalCoefficient_eq_sum_subgroup` to this sum.

The sum `steinbergDiagonalSum` ranges over permutations \(w\) increasing
on each row, and takes the entry with row \(wv\) and column \(wva\), where
\(v\) reverses each row. Here \(x\) is the evaluated product of the
parahoric ratios from V.3. If two coordinates in a row have the same
image column, the right coefficient vanishes, and
`mul_parahoricMatrix_apply` gives zero for the entry. The remaining
permutations satisfy \(wv\in W_Lu\) by
`rowIncreasing_no_repeatedColumn_iff`. The proof reindexes by the
subgroup and uses `mul_parahoricMatrix_diagonal`.

The cyclic row shift and the identity both meet the hypotheses of this
calculation. For the shift,
`parahoricCoefficient_rowRotation` gives the required equality of
specialized values of \(x\). The two calculations give the same sum over
\(W_L\times W_L\). The theorem applies to these specialized matrices and
diagonal sums. Its data are the coefficient functions, the parameter
tuple, and the index permutations.

## Source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires : un lemme fondamental*, *Canadian Journal of Mathematics* **43** (1991),
§ V 3, parahoric coefficient (printed pp. 867–868), and proof of Proposition
V 6, diagonal trace formulas (pp. 871–872). [DOI](https://doi.org/10.4153/CJM-1991-049-5)
