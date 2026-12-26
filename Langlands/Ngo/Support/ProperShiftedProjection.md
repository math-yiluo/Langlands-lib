# The projection formula on a shifted class

`ProperShiftedProjectionStatement` computes the projection step in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.2, p. 117. The action of the Tate module in §7.4.6, p. 119, uses \(i=-1\).

Let \(f:Y\to\operatorname{Spec}K\) be proper, where \(K\) has positive characteristic different from the prime \(\ell\). Write \(U=f^*\), \(L=Rf_!\), \(A=L\mathbf1_Y\), with \(\overline{\mathbf Q}_\ell\) coefficients. Take bounded constructible complexes \(H\) on the point and \(V\) on \(Y\), a map \(a:\mathbf1[-i]\to H\), and \(b:UH\to V\). Define the map
\[
 H\otimes A \longrightarrow A\otimes H
 \longrightarrow L(\mathbf1_Y\otimes UH)
 \longrightarrow LV
\]
by braiding, the exceptional projection formula and \(L\) of the left unitor followed inside \(L\) by \(b\). Inserting \(a\) on the left using the shifted inverse left unitor and the shift constraint on \(-\otimes A\) gives \(u:A[-i]\to LV\).

For \(y\) of ordinary degree \(m\) write \(\bar y:\mathbf1_Y[-m]\to\mathbf1_Y\) for its source-shifted representative and \(y^\sharp:\mathbf1[-m]\to A\) for the proper adjoint. Set \(j=i+m\). Split the source shift \([-j]\) in the order \([-m][-i]\). Then \(y^\sharp[-i]\) followed by \(u\) is the proper adjoint of
\[
 \mathbf1_Y[-m][-i]\xrightarrow{\bar y[-i]}\mathbf1_Y[-i]
 \simeq U(\mathbf1[-i])\xrightarrow{Ua}UH\xrightarrow{b}V.
\]
The adjoints use `cupSource` to identify the pullback of a shifted unit. The order of the shifts permits direct comparison with the external product. This calculation uses compatibility of projection and proper adjunction with shifts.
