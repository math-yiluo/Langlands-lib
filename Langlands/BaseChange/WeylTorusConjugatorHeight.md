# Conjugator heights modulo a rational maximal torus

Let \(F\) be a nonarchimedean local field, \(T\) a rational maximal torus of
\(\mathrm{GL}_n(F)\), and \(\sigma\) the logarithmic matrix height `matrixHeight`
(the logarithm of the largest residue-normalized absolute value of an entry of a
matrix or of its inverse). Write \(|D(t)|\) for `T.discriminantWeight t`, the
residue-normalized absolute value of the Weyl discriminant of \(t\).

`WeylTorusConjugatorHeightStatement` says that there is a constant \(C \ge 0\),
depending only on \(T\), such that for every regular point \(t\) of \(T\) and
every \(x \in \mathrm{GL}_n(F)\) some \(s \in T\) satisfies

\[
\sigma(sx) \le C\bigl(1 + \sigma(x^{-1}tx) + |\log |D(t)||\bigr).
\]

The theorem `exists_conjugator_matrixHeight_le` proves it. Since
\((sx)^{-1}t(sx) = x^{-1}tx\), the conjugator of a given conjugate is determined
only modulo \(T\). The statement says that a representative of the coset \(Tx\)
can be chosen whose height is controlled by the height of the conjugate, up to a
loss linear in \(|\log|D(t)||\). In bounds for orbital integrals over
\(T\backslash \mathrm{GL}_n(F)\), it turns decay in \(\sigma(x^{-1}tx)\) into
decay in \(\sigma(x)\) on a suitable set of coset representatives.

## The implemented proof

**Diagonalizing frame.** Choose a regular semisimple \(\gamma\) whose
centralizer is \(T\) (the defining property of a `WeylTorus`). Let \(E\) be the
splitting field of its characteristic polynomial, with the spectral norm
(`LocalField.FiniteExtension.normedField`), which is ultrametric and restricts to
the norm of \(F\). The characteristic polynomial is separable, so
`exists_mul_eq_diagonal_mul` gives \(q \in \mathrm{GL}_n(E)\) and distinct
\(d_1, \dots, d_n \in E\) with \(q\gamma = \operatorname{diag}(d)\,q\). Each
\(t \in T\) commutes with \(\gamma\), so \(q t q^{-1}\) commutes with
\(\operatorname{diag}(d)\) and is diagonal, \(\operatorname{diag}(\lambda)\)
(`eq_diagonal_of_commute_diagonal`). With \(w = qx\) and \(y = x^{-1}tx\) this
gives \(w y = \operatorname{diag}(\lambda)\, w\). The image of \(D(t)\) in
\(E\) is \(\prod_{a \ne b}(1 - \lambda_a/\lambda_b)\): the Weyl discriminant
commutes with field homomorphisms, is invariant under conjugation, and on a
diagonal matrix is the product over off-diagonal matrix units by `map_weylDiscriminant_eq_prod_of_conj` in
`WeylDiscriminantEigenvalues`. It is nonzero because \(t\) is
regular (`det_ordinaryWeylDifferential`).

**Row norms and Galois conjugation.** For a square matrix \(A\) over \(E\), let
\(\rho_j(A)\) be the largest norm of an entry in its \(j\)-th row (`rowNorm`). Put
\(r_j = \rho_j(w)/\rho_j(q)\). If \(d_i\) and \(d_j\) have the same minimal
polynomial over \(F\), then, \(E/F\) being normal, some \(F\)-automorphism
\(\tau\) of \(E\) maps \(d_i\) to \(d_j\), and \(\tau\) preserves the spectral
norm (`spectralNorm_eq_of_equiv`). Applying \(\tau\) entrywise to
\(q\gamma = \operatorname{diag}(d)\, q\) shows that \(\tau\) of the \(i\)-th row of
\(q\) is a scalar multiple \(c\) of the \(j\)-th row
(`apply_eq_mul_of_mul_eq_diagonal_mul`). The same scalar relates the rows of
\(w = qx\), because \(x\) has entries in \(F\). Hence \(r_i = r_j\)
(`rowNorm_mul_rowNorm_eq_of_galois`).

**The torus element.** Fix \(\pi \in F\) with \(0 < |\pi| = \rho < 1\). For each
\(j\), choose an integer \(k_j\) with \(\rho < \rho^{k_j} r_j \le 1\)
(`exists_zpow_mul_mem_Ioc`). The choice depends only on \(r_j\), so it is
constant on the classes of conjugate eigenvalues. The minimal polynomials of the
\(d_j\) are the distinct irreducible factors of the squarefree characteristic
polynomial. The Chinese remainder theorem (`exists_aeval_eq_of_minpoly`) gives
\(Q \in F[X]\) with \(Q(d_j) = \pi^{k_j}\) for all \(j\). The matrix
\(s = Q(\gamma)\) has entries in \(F\), commutes with \(\gamma\) and satisfies
\(q s q^{-1} = \operatorname{diag}(\pi^{k_j})\) (`mul_aeval_eq_of_mul_eq`,
`aeval_diagonal`, `map_aeval_eq`). In particular \(s\) is invertible and lies in
the centralizer \(T\) of \(\gamma\).

**Entries of \(sx\).** In \(E\), \(sx = q^{-1}\operatorname{diag}(\pi^{k_j})\,w\).
The \(j\)-th row of \(\operatorname{diag}(\pi^{k_j})\,w\) has norm
\(\rho^{k_j} r_j \rho_j(q) \le \rho_j(q)\). By the ultrametric inequality every
entry of \(sx\) has norm at most \(\|q\|^2\), where \(\|\cdot\|\) is `glNorm`,
the larger of the entry norms of a matrix and of its inverse.

**Entries of \((sx)^{-1}\).** In \(E\),
\((sx)^{-1} = w^{-1}\operatorname{diag}(\pi^{-k_j})\, q\). The choice of \(k_j\)
gives \(|\pi^{-k_j}|\,|q_{jb}| \le \rho^{-1}\rho_j(w)\). The columns of \(w^{-1}\)
are controlled by Lagrange interpolation. With
\(p_j(X) = \prod_{l \ne j}(X - \lambda_l)\) (`lagrangeNumerator`), the relation
\(w y = \operatorname{diag}(\lambda)\, w\) gives the outer product identity
\(p_j(y)_{ab} = (w^{-1})_{aj}\, p_j(\lambda_j)\, w_{jb}\)
(`aeval_lagrangeNumerator_apply`). Here \(p_j(\lambda_j) \ne 0\) by regularity,
so the outer product has rank one. Every eigenvalue \(\lambda_l\) and its inverse
have norm at most \(\|y\|\) (`norm_eigenvalue_le`), so this gives
\(|(w^{-1})_{aj}|\,|p_j(\lambda_j)|\,\rho_j(w) \le \|y\|^{\,n-1}\)
(`norm_inv_mul_prod_mul_rowNorm_le`). The discriminant product is at most
\(\|y\|^{3n^2}|p_j(\lambda_j)|\) (`norm_prod_offDiag_le`). Together these give
`norm_inv_mul_rowNorm_mul_disc_le`:

\[
|(w^{-1})_{aj}|\;\rho_j(w)\;\Bigl|\prod_{a' \ne b'}(1 - \lambda_{a'}/\lambda_{b'})\Bigr|
\le \|y\|^{3n^2 + n}.
\]

So every entry of \((sx)^{-1}\) times \(D(t)\) has norm at most
\(\rho^{-1}\|y\|^{3n^2+n}\). The four preceding steps form
`exists_commute_entry_bounds`. That lemma is stated over an abstract ultrametric
normed field \(E\), and takes the Galois isometries and the interpolation as
hypotheses.

**Back to \(F\).** The value \(\|y\|\) is attained at an entry \(h \in F\) of
\(y\) or of \(y^{-1}\), so \(|h| \le e^{\sigma(y)}\) for the residue-normalized
absolute value. Choose \(\kappa \in F\) whose norm is at least
\(\max(1, \|q\|^2, \rho^{-1})\), and put \(N = 3n^2 + n\). The bounds above become
\(\|(sx)_{ab}\| \le \|\kappa\|\) and
\(\|(sx)^{-1}_{ab}\, D(t)\| \le \|\kappa h^N\|\), between elements of \(F\). The
norm of \(E\) restricted to \(F\) defines the valuation of \(F\), so these
inequalities hold also for the residue-normalized absolute value
(`LocalField.residueNormalizedAbsoluteValue_le_of_vle`), with no comparison of
exponents between the two absolute values. Hence all entries of \(sx\) and
\((sx)^{-1}\) are bounded by
\(B = |\kappa|\, e^{N\sigma(y)}\, e^{|\log|D(t)||}\), and

\[
\sigma(sx) \le \log B = \log|\kappa| + N\sigma(y) + |\log|D(t)||.
\]

The constant is \(C = \max(\log|\kappa|, N, 1)\). It depends on \(T\) through
\(\gamma\) and \(q\), but not on \(t\) or \(x\). In rank zero the height vanishes
and \(C = 0\) works.

## Auxiliary results

The file also proves general facts used above:

- the row-norm API (`rowNorm`, `norm_le_rowNorm`, `exists_rowNorm_eq`,
  `rowNorm_pos`, `rowNorm_eq_mul_of_apply_eq`, `rowNorm_le_entryNorm`,
  `one_le_rowNorm_mul_glNorm`);
- the ultrametric product bound `norm_mul_apply_le`;
- `mul_inv_eq_diagonal_inv_mul`, which inverts a diagonalization;
- `exists_entryNorm_eq`, which says the largest entry is attained.
