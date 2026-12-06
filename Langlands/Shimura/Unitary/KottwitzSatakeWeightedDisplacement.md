# Weyl invariance of the weighted displacement determinant

For diagonal entries \(d_{\tau,k}\) on the CM factors selected by the section, `geometricDiagonalDiscriminant` takes the product of \(\lvert 1-d_{\tau,l}/d_{\tau,k}\rvert\) over all ordered pairs \(k\ne l\) in each factor. Permuting the entries reindexes those ordered pairs.

The determinant of graded upper unipotent displacement contributes only the pairs \(k<l\). For each such pair, multiplying the contribution for the reversed pair by \(\lvert d_{\tau,l}/d_{\tau,k}\rvert\) gives the contribution for the original pair. Consequently, the square of the norm of the determinant is the full product times \(\prod_{\tau,k<l}\lvert d_{\tau,l}/d_{\tau,k}\rvert\).

For the prescribed diagonal norms \(\lvert d_{\tau,k}\rvert=p^{-a_{\tau,k}}\), the latter product is \(p^{2\rho(a)}\). Counting how often a position occurs as a first or second index gives the coefficients \(n-1-2k\) of `twoRhoPairing a` with zero-based indices. The square of the Satake weight \((\sqrt p)^{-2\rho(a)}\) cancels this product. `sq_weightedDisplacement` gives the resulting square identity. `IsWeylPoint.conj_regular_weightedDisplacement` uses conjugation by the labelled permutation matrices to reindex the full product and compares the two nonnegative weighted norms.

This is the diagonal calculation in the regular-element comparison of Cartier, *Representations of \(p\)-adic groups: a survey*, §4.2 (B), formulas (20)–(23), printed pp. 147–148. The chart determinant and the sum over the selected CM factors give the coordinate form used here.
