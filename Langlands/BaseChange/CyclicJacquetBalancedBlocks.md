# Induced blocks of the equal-row Jacquet table

For the equal-row table of Waldspurger 1991, III.5, the target block of rank \(n_i\) is induced from \(r\) cuts of the same length \(k_i=n_i/r\). Each cut starts after \(\sum_{\ell<i} k_\ell\) positions in a source Steinberg row. The target factors retain the source row order and hence the phases \(1,\zeta,\ldots,\zeta^{r-1}\).

`cyclicJacquetBalancedBlocks` identifies the representation of this table with the external tensor of the centered cyclic Steinberg products in the target blocks. The determinant power on block \(i\) is \((d+1-k_i)/2-\sum_{\ell<i} k_\ell\), where \(d+1\) is the source row rank. The proof compares the positive cell indices with the uniform refinement, uses `cyclicJacquetSteinbergCellModel` in each position, then commutes the common determinant twist with normalized induction.
