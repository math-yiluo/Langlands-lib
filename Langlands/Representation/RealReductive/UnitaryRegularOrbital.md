# Compactness of conjugators for separated unitary spectra

Let \(G=\prod_i U(p_i,n-p_i)\) be the matrix group of [UnitaryCartan](UnitaryCartan.md),
with signature \(p_i\) interpreted as \(\min(p_i,n)\). For an injective list of
eigenvalues \(d\), `diagonalSpectralProjection d k Y` evaluates the Lagrange
interpolation polynomial

\[
P_k(Y)=\frac{\prod_{l\ne k}(Y-d_l I)}{\prod_{l\ne k}(d_k-d_l)}.
\]

The polynomial is evaluated by `indexProduct` from
[SignatureSimilitudeDeformation](../../Shimura/Unitary/SignatureSimilitudeDeformation.md).
The matrix-entry argument applies the spectral projection computation of
[HarrisShelstadRegularCompactness](../../Shimura/PEL/HarrisShelstadRegularCompactness.md)
directly to products of signature-unitary matrix groups.

Conjugating a diagonal matrix to \(Y=g_i^{-1}\operatorname{diag}(d)g_i\)
conjugates the coordinate projection \(E_{kk}\) to \(P_k(Y)\).
Since the entries of \(g_i^{-1}\) are those of \(g_i^*\) with row and column
signature signs, the absolute value of the \((a,a)\) entry of this
projection is \(|(g_i)_{ka}|^2\).

In `exists_compact_unitary_conjugators`, the projection entries are continuous
on the product of the compact set of injective spectra and the compact set of
conjugates. Their uniform bound gives a bound for every entry of each
conjugator. The map `unitaryMatrices` is a closed embedding. Its graph with the
signature adjoint identifies the unitary group with a closed subspace of
matrices and their inverses. Taking the preimage of a compact closed ball in
matrix-entry coordinates gives a compact set of conjugators.

`exists_compact_unitary_orbit_support` applies this result to the spectra of a
compact set of regular angles and to the topological support of a compactly
supported function \(f\). For all those angles, the supports of
\(g\mapsto f(g^{-1}t_\theta g)\) lie in one compact subset of \(G\).
