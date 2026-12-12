# Paired complex coordinates for real block parabolics

The flags in Mœglin–Waldspurger I.7, printed pp. 626–627, use complex subspaces exchanged in pairs by real conjugation. For an involutive basis permutation \(\sigma\), let \(S\) be its permutation matrix. The matrix
\[
P=\frac{1+i}{2}\,1+\frac{1-i}{2}\,S
\]
acts as the identity on the positive eigenspace of \(S\) and as multiplication by \(i\) on the negative eigenspace. Its inverse interchanges the two coefficients. In particular \(P\) is symmetric and \(P^2=S\).

`blockPairedRealCoordinates` identifies the real matrices, after conjugation by \(P\), with matrices satisfying \(S\overline M S=M\). For the converse it conjugates back and checks that every entry is real. `blockPairedCartan` shows that the negative transpose in real coordinates becomes \(M\mapsto-SM^{\mathsf T}S\) in the paired basis. These are the two operations used in the block parabolic normalizer calculation.
