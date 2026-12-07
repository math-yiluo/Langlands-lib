# Heights on lower unipotent translates over ℝ and ℂ

Let \(F\) be \(\mathbb R\) or \(\mathbb C\) (an `RCLike` field) and let
\(\lVert g\rVert_H=\max(1,\lVert g\rVert,\lVert g^{-1}\rVert)\) be the
height `unitHeight` of
`Langlands.Representation.Archimedean.BanachModerateGrowth`, for the
\(\ell^\infty\) operator norm on \(N\times N\) matrices
(`Matrix.Norms.Operator`). Fix \(S\in\mathrm{GL}_N(F)\). The module proves
that on the translates \(h=LS\) with \(L\) lower unitriangular, the height
of \(h\) is dominated by a spherical weight:
\[
\lVert h\rVert_H\le C_S\,\varphi_f(h),\qquad f_p=N(p+1)\quad(0\le p<N),
\]
where \(\varphi_f\) is the spherical weight `sphericalWeight` of
`Langlands.Representation.NormalizedIntertwining.Archimedean.IntertwiningSphericalWeight`,
\(\varphi_f(\operatorname{diag}(a)\,u\,k)=\prod_p\lVert a_p\rVert^{f_p}\).
This is the estimate that turns the polynomial height factor of a
majorant into a shift of the spherical exponent, in
`Langlands.Representation.NormalizedIntertwining.Archimedean.IntertwiningMajorantIntegrabilityProof`.
Everything is in the namespace
`Langlands.NormalizedIntertwining.Archimedean.HeightBound`.

## Matrix norms and determinants

- `norm_apply_le_norm`: \(\lVert A_{ij}\rVert\le\lVert A\rVert\).
- `norm_le_of_apply_le`: if \(0\le x\) and every entry of \(A\) has norm
  \(\le x\), then \(\lVert A\rVert\le Nx\).
- `norm_le_norm_of_apply_le`: entrywise domination of norms gives
  domination of operator norms.
- `norm_det_le`: if every entry has norm \(\le x\), then
  \(\lVert\det A\rVert\le N!\,x^N\) (Mathlib's `Matrix.det_le` for the
  absolute value `‖·‖` of \(F\)).
- `norm_unitary_le`: a matrix \(k\) in the unitary group
  (`unitaryCompact F N`) has \(\lVert k\rVert\le N\), since its entries
  have norm \(\le1\) (`entry_norm_bound_of_unitary`).

## Padded minors

`GramFormula.padded q b` (`Langlands.Representation.Archimedean.PrincipalSeriesGramFormula`)
agrees with \(b\) on the rows and columns \(\ge q\) and with the identity
elsewhere; for \(b\) upper triangular its determinant is the tail product
\(\prod_{l\ge q}b_{ll}\) (`GramFormula.det_padded`, with
`GramFormula.diagonalTail`). These padded minors replace a Cauchy–Binet
argument.

- `padded_mul`: for \(T\) upper triangular,
  \(\operatorname{padded}_q(TX)=\operatorname{padded}_q(T)\operatorname{padded}_q(X)\).
  On a row \(r\ge q\) the entries \(T_{rl}\) vanish for \(l<r\), so only
  columns \(l\ge q\) of \(T\) contribute; on a row \(r<q\) both sides are
  the unit row.
- `det_padded_swap`: for \(L\) lower unitriangular and \(p\le q\), let
  \(L'\) be \(L\) with the columns \(p\) and \(q\) exchanged. Then
  \(\operatorname{padded}_q(L')\) is lower triangular with diagonal entries
  \(1\) except \(L_{qp}\) at position \(q\), so its determinant is
  \(L_{qp}\).
- `norm_apply_le_diagonalTail`: if \(L=TX\) with \(T\) upper triangular,
  \(L\) lower unitriangular and every entry of \(X\) of norm \(\le M\),
  \(M\ge1\), then for \(p\le q\)
  \[
  \lVert L_{qp}\rVert\le N!\,M^N\Bigl\lVert\prod_{l\ge q}T_{ll}\Bigr\rVert.
  \]
  Exchanging the columns \(p,q\) commutes with left multiplication by
  \(T\); by `padded_mul` and `GramFormula.det_padded`,
  \(L_{qp}=\prod_{l\ge q}T_{ll}\cdot\det\operatorname{padded}_q(X')\), and
  the entries of \(\operatorname{padded}_q(X')\) have norm \(\le M\), so
  `norm_det_le` applies.

## The height bound

`heightExponent N` is \(f_p=N(p+1)\). `prod_prod_ite_le` is the
rearrangement \(\prod_r\prod_{l\ge r}x_l=\prod_l x_l^{\,l+1}\).

`exists_unitHeight_le S`: there is \(C\) such that every \(h\) with
\(hS^{-1}\) lower triangular with unit diagonal satisfies
\(\lVert h\rVert_H\le C\,\varphi_f(h)\). The proof:

1. Write \(h=\operatorname{diag}(a)\,u\,k\) (Iwasawa decomposition,
   `PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact`)
   and \(L=hS^{-1}=TX\) with \(T=\operatorname{diag}(a)u\) upper triangular
   with diagonal \(a\) and \(X=kS^{-1}\). The entries of \(X\) have norm
   \(\le M=\max(1,N\lVert S^{-1}\rVert)\), by `norm_unitary_le`.
2. With \(C_0=N!\,M^N\) and \(D_r=\lVert\prod_{l\ge r}a_l\rVert\),
   `norm_apply_le_diagonalTail` gives \(\lVert L_{rc}\rVert\le C_0D_r\) for
   \(c\le r\); the other entries vanish. On the diagonal this gives
   \(1\le C_0D_r\).
3. Put \(x=\prod_r C_0D_r\ge1\). Every entry of \(L\) has norm \(\le x\).
   Since \(\det L=1\), \(L^{-1}\) is the adjugate of \(L\), whose entries
   are determinants of matrices with entries of norm \(\le x\), hence of
   norm \(\le N!\,x^N\). So \(\lVert L\rVert_H\le(1+N+N\cdot N!)\,x^N\).
4. By `sphericalWeight_iwasawa` and `prod_prod_ite_le`,
   \(x^N=C_0^{N^2}\prod_r D_r^N=C_0^{N^2}\prod_l\lVert a_l\rVert^{N(l+1)}
   =C_0^{N^2}\varphi_f(h)\).
5. Finally \(\lVert h\rVert_H\le\lVert L\rVert_H\lVert S\rVert_H\)
   (`unitHeight_mul_le`), giving the constant
   \(C=(1+N+N\cdot N!)\,C_0^{N^2}\lVert S\rVert_H\).
