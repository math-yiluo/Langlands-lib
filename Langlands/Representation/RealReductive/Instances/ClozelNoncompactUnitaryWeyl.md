# Weyl conjugacy of forms on the compact Cartan subalgebra of \(U(n-1,1)\)

The main theorem is `isWeylConjugate_cartanForm_iff`. Let \(0<n\), and let
\(\mathfrak t\) = `clozelCartan n` be the diagonal compact Cartan subalgebra
of \(\mathfrak u(n-1,1)\) (module `ClozelNoncompactUnitaryCartan`). Two
forms `cartanForm ν` and `cartanForm ν'` are `IsWeylConjugate`, that is,
`cartanForm ν'` \(=w\cdot\) `cartanForm ν` for some \(w\) in the normalizer
\(N_{G^0}(B)\) of the compact Cartan subgroup \(B\), if and only if
\[
  \nu=\nu'\circ\sigma
\]
for a permutation \(\sigma\) of \(\{0,\dots,n-1\}\) with
\(\sigma(k)<n-1\iff k<n-1\). Such a \(\sigma\) fixes \(n-1\) and permutes
the first \(n-1\) coordinates. The theorem thus describes the compact Weyl
group as \(S_{n-1}\times S_1\), the case \((p,q)=(n-1,1)\) of the
permutations of \(\mathfrak u(p,q)\) preserving the two signature blocks.
The group is \({}^0G=U(n-1,1)\) of `clozelNoncompactZero n`. Matrices of
its elements are `clozelMatrix g` (module `ClozelNoncompactUnitaryTorus`),
and \(J\) = `signatureMatrix n (n - 1)` \(=\operatorname{diag}(1,\dots,1,-1)\).

## Monomial matrices

A matrix \(A\) is monomial with permutation \(\tau\) if \(A_{pq}=0\) unless
\(p=\tau(q)\).

- `exists_perm_of_isDiag_conj`: if \(A'A=AA'=1\), \(h\) is injective and
  \(A'\operatorname{diag}(h)A\) is diagonal, with diagonal \(D\), then \(A\) is monomial.
  From \(\operatorname{diag}(h)A=AD\), a nonzero \(A_{pq}\) forces
  \(h_p=D_{qq}\), so each column has its nonzero entries in a single row
  \(\tau(q)\), and \(A'A=1\) makes \(\tau\) injective.
- `conj_diagonal_apply`: for monomial \(A\) with \(A'A=1\),
  \((A'\operatorname{diag}(x)A)_{ij}=x_{\tau(j)}\delta_{ij}\);
  `conj_diagonal_apply_self` and `conj_diagonal_isDiag` are its two
  halves.
- `apply_perm_ne_zero`: the entries \(A_{\tau(q)q}\) are nonzero.
  `support_of_mul_eq_one`: \(A'\) is then monomial with permutation
  \(\tau^{-1}\).
- `signature_iff_of_monomial`: if moreover \(AJA^{*}=J\), then
  \(\tau(q)<n-1\iff q<n-1\). The \((\tau(q),\tau(q))\) entry reads
  \(J_{qq}\,|A_{\tau(q)q}|^2=J_{\tau(q)\tau(q)}\), and the signs must agree.

## Group elements normalizing \(\mathfrak t\)

- `clozelMatrix_mul_signatureMatrix_mul_conjTranspose`: \(gJg^{*}=J\) for
  \(g\in U(n-1,1)\), from the unitarity relation \(g\,(Jg^{*}J)=1\).
- `exists_support_of_adjoint_inv_mem`: if \(\operatorname{Ad}(w)^{-1}\)
  maps \(\mathfrak t\) into itself, the matrix of \(w\) is monomial. Apply
  `exists_perm_of_isDiag_conj` to
  \(H=\operatorname{diag}(i\cdot0,\dots,i(n-1))\).
- `adjoint_mem_clozelCartan_of_support` and
  `adjoint_inv_mem_clozelCartan_of_support`: conversely, monomial matrices
  give \(\operatorname{Ad}(w)^{\pm1}\mathfrak t\subseteq\mathfrak t\).
- `mem_weylNormalizer_of_support`: for \(0<n\), an element with monomial
  matrix lies in \(N_{G^0}(B)\). The group \({}^0G\) is connected
  (`connectedSpace_clozelNoncompactUnitary_zeroGroup`), so \(G^0\) is all
  of it. Conjugation by \(w\) preserves \(B\) because
  \(\operatorname{Ad}(w)^{\pm1}\) preserve \(\mathfrak t\).
- `weylAct_cartanForm_of_support`: if the matrix of \(w\) is monomial with
  permutation \(\tau\), then \(w\cdot\) `cartanForm ν` \(=\)
  `cartanForm (ν ∘ τ⁻¹)`. Here
  \((w\cdot\lambda)(X)=\lambda(w^{-1}Xw)\), the diagonal of
  \(w^{-1}Xw\) is \(X_{\tau(j)\tau(j)}\), and reindexing the sum by
  \(\tau\) gives the formula.

## Permutation matrices

- `signaturePermutationUnit_support`: the permutation matrix
  `signaturePermutationUnit σ` is monomial with permutation \(\sigma\).
- `permutationUnit_mem_unitary`: if \(\sigma\) preserves the signature
  blocks, this matrix is unitary for \(J\), by
  `signaturePermutationUnit_gram`.
- `clozelWeylElement σ hσ` is this matrix as an element of \({}^0G\), and
  `clozelMatrix_clozelWeylElement` records its matrix.

## Proof of `isWeylConjugate_cartanForm_iff`

Suppose `cartanForm ν'` \(=w\cdot\) `cartanForm ν`. The matrix of \(w\) is
monomial with some permutation \(\tau\)
(`exists_support_of_adjoint_inv_mem`). This \(\tau\) preserves the
signature blocks (`signature_iff_of_monomial`), and
`weylAct_cartanForm_of_support` with `cartanForm_injective` gives
\(\nu'=\nu\circ\tau^{-1}\), that is, \(\nu=\nu'\circ\tau\). Conversely,
for \(\nu=\nu'\circ\sigma\) the element `clozelWeylElement σ hσ` lies in
\(N_{G^0}(B)\) and carries `cartanForm ν` to
`cartanForm (ν' ∘ σ ∘ σ⁻¹)` \(=\) `cartanForm ν'`.
