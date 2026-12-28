# Weighted matrix coordinates under conjugation

The change of root coordinates needed in AGIKMS v3 §1.7 and Appendix A.6 can be checked on individual matrix coefficients. This file derives the criterion using the matrix conventions of `ArchimedeanTits` and the quotient measures of `ArchimedeanEntryVolume`.

`Data.frame` realizes the Cartan-paired root bases of `ArchimedeanMatrixFrame` as an `EntryFrame`. `Data.fromSplitting` does the same after restriction to a smaller split part. For an orthogonal form with permutation matrix, `symmetric_data` requires the fixed-axis condition. It uses `FormLie.split_diagonal`, so the proof includes a split two-dimensional residual plane. The form equation pairs two matrix coefficients with opposite signs. Cubing the weighted entries preserves this equation whenever the weights agree on a reflected pair, as `symmetric_stable` shows.

`Data.exists_weighted` allows different weights on transposed positions given stability of the Lie algebra under weighted cubing. The diagonal split action attaches the same weight to every matrix with support inside a root vector's support, provided it belongs to the Lie algebra. Thus weighted cubing preserves the root space. Apply `SignedEntries.exists_basis` to each space and use the uniqueness of the weight of a nonzero entry to combine these bases. This construction need not be Cartan-paired.

For a monomial representative \(g e_i=c_i e_{p(i)}\), `Balanced` asks that
\[
 (d_{p(i),p(j)} c_i)^2 = (d_{ij} c_j)^2
\]
for the real coordinate multipliers \(d\) viewed in the coefficient field. This includes signed permutations preserving the multipliers. From \(Yg=gX\) for \(Y=\operatorname{Ad}(g)X\), one gets \(Y_{p(i),p(j)} c_j=c_i X_{ij}\). Thus the weighted entries agree up to sign, including both real and imaginary coordinates. `Balanced.moves` gives the hypothesis for `EntryFrame.product` and `EntryFrame.transport`.
