# Constant Weyl representatives for residue flags

Let \(G\) have a split pinning over a field \(k\), with positive Borel
\(B\) and maximal torus \(T\). For any field extension \(K/k\),
`Langlands.Ngo.Local.DiscBruhatFrameStatement` asserts that each
\(g\in G(K)\) admits a factorization
\[
  g=x\, n_K\, y,\qquad x,y\in B(K),\quad n\in N_G(T)(k).
\]
Here \(n_K\) is the constant point obtained from \(n\). The two Borel
factors may vary with \(K\). No uniqueness is asserted.

This auxiliary statement for the local fixed flag problem of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §3.7, pp. 46–47, combines
rational Bruhat decomposition with constancy of the Weyl classes of a
split maximal torus. Applied to a residue point, the factorization gives
a flag \(x^{-1}gB=n_K B\) defined over the field of the pinning. This
feature matters when differentiating with respect to coefficients in \(K\).
