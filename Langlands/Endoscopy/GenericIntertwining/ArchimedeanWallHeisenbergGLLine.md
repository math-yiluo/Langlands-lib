# Compact scalar matrices on complex general linear factors

`glCentralCharacter χ` is the continuous homomorphism from $\mathbb C^\times$ to the multiplicative monoid of $\mathbb C$ obtained by multiplying all the coordinate characters. For an irreducible Hilbert representation $\tau$ of $\mathrm{GL}_n(\mathbb C)$ and `IsGLCharacterParameter τ χ`, `gl_compact_scalar` proves
\[
  \tau(z I_n)=\Big(\prod_{i\in\mathrm{Fin}(n)}\chi_i(z)\Big)\operatorname{Id},\qquad |z|=1.
\]
If `Fin n` is a subsingleton, `glLineAction` therefore supplies the general linear test of `ArchimedeanWallHeisenbergBlocks`. When an index is given it is the unique one, and in dimension zero the test is vacuous.

This is an internal calculation for the unitary rank-one reduction of the same-Levi integral in AGIKMS, arXiv:2410.13504v3, Appendix A.6, p. 151. The calculation uses the character and representation conventions of `ArchimedeanComplexLeviAssembly` and `ArchimedeanGLFactorParameters`.

On the standard module, centrality turns right translation by $z I_n$ into the left translation governed by principal series covariance. Every modulus factor is one. The identity `ComplexPermutation.complexPositionCharacter_eq_get` then gives the product in the displayed formula. The Langlands parameter provides a nonzero standard intertwiner and an infinitesimal equivalence. Choose an image vector different from zero and carry it back along that equivalence. Both maps intertwine the compact action, so the same scalar acts on this vector. As in the central calculation in `GLCentralNegOne`, `eq_smul_one_of_isTopologicallyIrreducible` extends the equality to the full space by closed invariance of the eigenspace.
