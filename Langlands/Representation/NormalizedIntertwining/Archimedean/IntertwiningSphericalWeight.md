# Spherical weights on archimedean general linear groups

Let \(F\) be \(\mathbb R\) or \(\mathbb C\) (an `RCLike` field), let
\(K=U_N(F)\) be the unitary group (`unitaryCompact F N`) and let
\(e\in\mathbb R^N\). Every \(g\in\mathrm{GL}_N(F)\) has an Iwasawa
decomposition \(g=\operatorname{diag}(a)\,u\,k\) with \(u\) upper
unipotent and \(k\in K\)
(`PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact`).
This module defines the function
\[
\varphi_e(g)=\prod_{p}\lVert a_p\rVert^{e_p}
\]
on all of \(\mathrm{GL}_N(F)\), without choosing a decomposition, and
proves its basic properties. It is the archimedean analogue of the
positive spherical functions \(\Psi_\chi\) of
`Langlands.Group.GL.IwasawaSphericalFunction`, used for the convergence of
intertwining integrals in
`Langlands.Representation.NormalizedIntertwining.Archimedean.PositiveIntertwiningConvergence`.

## Gram determinants

`gramDet i x` is the real part of `ComplexGramFormula.gram i x x̄`, the
determinant of the matrix that agrees with \(x x^{*}\) on rows and
columns \(\ge i\) and with the identity elsewhere. It is the Gram
determinant \(G_i(x)\) of the rows \(i,\dots,N-1\) of \(x\).

- `continuous_gramDet`: \(G_i\) is continuous in \(x\).
- `gramDet_mul`: if \(b\) is upper triangular and \(\kappa\kappa^{*}=1\),
  then \(G_i(b\kappa)=\lVert\prod_{l\ge i}b_{ll}\rVert^2\). The proof
  applies `ComplexGramFormula.gram_mul` to \(b\kappa\) and
  \(\bar b\bar\kappa\), using \(\kappa\,\bar\kappa^{T}=1\), and
  `diagonalTail_map` to identify \(\overline{\prod b_{ll}}\) with the
  product of the conjugated diagonal.
- `diag_ne_zero`: if \(g=b\kappa\) is invertible with \(b\) upper
  triangular, every \(b_{pp}\) is nonzero (the determinant of \(g\) is
  \(\prod b_{pp}\det\kappa\)).
- `gramDet_pos`: \(G_i(g)>0\) for \(g\) invertible, by `gramDet_mul` on an
  Iwasawa decomposition.
- `diagonalTail_ne_zero`, `diagonalTail_succ`
  (\(\prod_{l\ge p}b_{ll}=b_{pp}\prod_{l\ge p+1}b_{ll}\)) and
  `upperTriangular_mul_apply_diag` (\((Tb)_{pp}=T_{pp}b_{pp}\) for
  upper triangular \(T,b\)) are the elementary facts used below.

## The spherical weight

`sphericalWeight e g` is
\[
\varphi_e(g)=\prod_{p}\Bigl(\frac{G_p(g)}{G_{p+1}(g)}\Bigr)^{e_p/2}.
\]

- `sphericalWeight_eq`: if \(g=b\kappa\) with \(b\) upper triangular and
  \(\kappa\kappa^{*}=1\), then \(\varphi_e(g)=\prod_p\lVert b_{pp}\rVert^{e_p}\):
  by `gramDet_mul` and `diagonalTail_succ`, \(G_p/G_{p+1}=\lVert b_{pp}\rVert^2\).
- `sphericalWeight_iwasawa`: \(\varphi_e(\operatorname{diag}(a)\,u\,k)=\prod_p\lVert a_p\rVert^{e_p}\)
  for \(u\) upper unipotent and \(k\in K\).
- `sphericalWeight_pos`: \(\varphi_e>0\); `continuous_sphericalWeight`:
  \(\varphi_e\) is continuous, as a finite product of real powers of
  quotients of positive continuous functions.
- `sphericalWeight_upperTriangular_mul`: for \(T\) invertible upper
  triangular, \(\varphi_e(Tg)=\prod_p\lVert T_{pp}\rVert^{e_p}\,\varphi_e(g)\);
  in particular \(\varphi_e\) is left invariant under upper unipotent
  matrices.
- `sphericalWeight_mul_unitary`: \(\varphi_e(gk)=\varphi_e(g)\) for \(k\in K\).
- `sphericalWeight_add`: \(\varphi_{e+f}=\varphi_e\varphi_f\);
  `sphericalWeight_zero`: \(\varphi_0=1\).

The last four follow from `sphericalWeight_eq` applied to an Iwasawa
decomposition of \(g\) and to the induced decomposition of \(Tg\) or
\(gk\).
