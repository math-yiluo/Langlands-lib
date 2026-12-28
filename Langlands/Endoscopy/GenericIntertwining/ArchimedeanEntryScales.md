# The factor relative to ordinary matrix entries

The Haar conventions of AGIKMS v3 §1.2 enter the intertwining integrals of §1.7 and Appendix A.6 through both the character and the splitting. This module computes the change from raw entries to weighted entries on the actual inversion space. It also gives the integrability and integral comparison with an arbitrary linear exponential chart.

## One factor per independent real coordinate

Suppose \(A\) has disjoint signed entries for \(e_j\) and \(D\) has disjoint signed entries for \(f_j=c_j e_j\), with nonzero real \(c_j\). Choose a nonzero entry \(p(i)\) of each \(A_i\). The crucial point is that several nonzero matrix coefficients can represent just one real parameter.

For each \(i\), some \(D_k\) has nonzero \(i\)-th coordinate in \(A\). For any \(j\) active on \(A_i\), the absolute value of \(e_j(D_k)\) is exactly that of this coordinate. Since \(|f_j(D_k)|=1\), all such \(j\) have the same \(|c_j|\). This is `SignedEntries.same_factor`. Rescaling \(A_i\) by \(1/c_{p(i)}\) therefore produces signed entries for \(f\). Compare the resulting additive Haar measure to that of \(D\) by signed basis independence and to that of \(A\) by the diagonal determinant. On the quotient, `EntryFrame.weighted_volume` gives
\[
 \mu_f=\left(\prod_i |c_{p(i)}|\right)\mu_e.
\]
The entries in `EntryFrame.pivot` exist by separation. The formula applies to the two inversion bases at the target and includes the empty product.

## Matrix specializations

`MatrixFrame.volume_eq` compares the multipliers \(d_{ij}\) to ordinary real and imaginary entries. The following two cases use the actual frames of `ArchimedeanLinearVolume` and `ArchimedeanBCVolume`.

* `unitary_volume` uses `unitaryRaw` as the reference. Write \(h\) for `traceAxes`, the number of pivots off the antidiagonal, and \(D\) for the inversion space's real dimension. At real character parameter \(a\), the factor over raw scale one is \((\sqrt{2})^h(\sqrt{|a|})^D\). In particular \(h=2\), \(D=3\) gives \(2|a|\sqrt{|a|}\).
* `odd_volume` gives the product of the `oddWeight` multipliers on the pivots of `oddRaw`, at a common field scale. A positive sum root has multiplier two per real axis and a negative short root has multiplier one half. The full list is in [the type B calculation](ArchimedeanBCVolume.md).

Finally `EntryFrame.integrable_iff` uses positivity and finiteness of the inverse absolute change-of-basis determinant from `ArchimedeanFieldQuotient`. `EntryFrame.integral_eq` gives the Bochner integral multiplied by exactly this determinant factor. Both statements compare charts with the same uniform scale.
