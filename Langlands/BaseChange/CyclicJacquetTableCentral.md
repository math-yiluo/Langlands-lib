# Central characters of cyclic Steinberg Jacquet tables

For a cell of size \(k\) after \(b\) entries of a source row of length \(n\), the norm of the scalar character on \(a\in F^\times\) is \(|a|^{k((n-k)/2-b)}\). The centered Steinberg factor and the unramified phase have unitary scalar characters, so only the real cut twist contributes to the norm. This is the scalar character calculation for the Jacquet summands of Waldspurger 1991, III.5.

`cyclicJacquetTableCentral` multiplies the cell characters through normalized induction and through the tensor over target blocks. Reindexing by the positive cells recovers the sum over the table entries, since a zero entry contributes zero. The block-scalar torus identifies with the entire center of the target Levi.
