# Integrability of majorants of archimedean intertwining integrals

This module proves
`Langlands.NormalizedIntertwining.Archimedean.intertwiningMajorantIntegrability`,
a proof of the statement `IntertwiningMajorantIntegrability` of
`Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedExistenceInputs`:
for \(F=\mathbb R\) and \(F=\mathbb C\) with their Borel σ-algebras, every
additive Haar measure \(\mu\) on \(F\), every block shape \(B\) of \(N\),
every permutation \(\sigma\) of its blocks and every \(c_0\in\mathbb R\),
there is \(c\) such that for all \(\lambda\) with
\(\lambda_i-\lambda_j>c\) on the inversions \((i,j)\) of \(\sigma\), every
continuous \(\Phi:\mathrm{GL}_N(F)\to\mathbb R\) with
\[
|\Phi(m\,u\,k)|\le\prod_i|\det m_i|_F^{\lambda_i+\rho_i}\,\lVert m\rVert_H^{c_0}
\qquad(m\in M_B,\ u\in N_B,\ k\in U_N(F))
\]
has integrable intertwining integrand
\(x\mapsto\Phi(w_\sigma^{-1}n(x)g)\) for every \(g\). Here
\(|\cdot|_F\) is `normalizedDeterminantAbs` (\(\lVert\cdot\rVert^{[F:\mathbb R]}\)),
\(\rho_i\) is `blockHalfExponent`, \(\lVert\cdot\rVert_H\) is `unitHeight`
for the \(\ell^\infty\) operator norm, \(w_\sigma\) is `weylRepresentative`
and \(n(x)\) is `inversionRadical`. The constant is
\(c=N+\max(c_0,0)\,N^2\) for \(N\ge1\) (and \(c=0\) for \(N=0\)).

The statement's Markdown cites Harish-Chandra's convergence lemma (Borel and
Wallach, *Continuous cohomology, discrete subgroups, and representations of
reductive groups*, 2nd ed., Chapter IV, Lemma 4.2) for the convergence. The
Lean proof takes a different, self-contained route: it dominates
\(|\Phi|\) by a spherical weight \(\varphi_e\) with a shifted exponent and
uses the Gindikin–Karpelevich-type convergence theorem
`PositiveIntertwining.positiveIntegral_spherical_lt_top` of
`Langlands.Representation.NormalizedIntertwining.Archimedean.PositiveIntertwiningConvergence`.
The auxiliary results are in the namespace
`Langlands.NormalizedIntertwining.Archimedean.MajorantIntegrability`.

## Spherical weights

For the spherical weight \(\varphi_e\) of
`Langlands.Representation.NormalizedIntertwining.Archimedean.IntertwiningSphericalWeight`:

- `sphericalWeight_smul`: \(\varphi_{te}=\varphi_e^{\,t}\), from the value
  \(\prod_p\lVert a_p\rVert^{e_p}\) on an Iwasawa decomposition.
- `sphericalWeight_diagonal_mul`: left multiplication by a diagonal matrix
  with entries of norm one leaves \(\varphi_e\) unchanged
  (`sphericalWeight_upperTriangular_mul`).

## Block exponents and the Levi factor

- `blockExponent F B lam` is \(e_p=[F:\mathbb R]\,(\lambda_{b(p)}+\rho_{b(p)})\),
  \(b(p)\) the block of the coordinate \(p\) (`BlockShape.coordinateBlock`).
- `blockHalfExponent_antitone`: \(\rho_j\le\rho_i\) for \(i<j\).
- `norm_leviEmbedding_leviProjection_le`,
  `unitHeight_leviEmbedding_leviProjection_le`: the block diagonal part of
  an element of the parabolic \(P_B\) has smaller operator norm and height
  (its entries are among those of the element, the others are zero; for
  the inverse use that the Levi projection is a homomorphism).
- `unitHeight_unitary_le`: \(\lVert k\rVert_H\le N+1\) on the unitary group,
  by `HeightBound.norm_unitary_le`.

## Domination by a spherical weight

`abs_le_of_majorant`: under the majorant hypothesis,
\[
|\Phi(h)|\le\varphi_e(h)\,\bigl((N+1)\lVert h\rVert_H\bigr)^{\max(c_0,0)},
\qquad e=\texttt{blockExponent }F\,B\,\lambda .
\]
Write \(h=Tk\) with \(T=\operatorname{diag}(a)u\) upper triangular
(`PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact`).
Then \(T\in P_B\); let \(m\) be its Levi projection and
\(v=m^{-1}T\), which lies in the unipotent radical, so \(h=m\,v\,k\). Each
block \(m_i\) is upper triangular with diagonal entries
\(a_{\mathrm{index}(i,q)}\), so
\(\prod_i|\det m_i|_F^{\lambda_i+\rho_i}=\prod_p\lVert a_p\rVert^{e_p}=\varphi_e(h)\)
(`sphericalWeight_iwasawa`, reindexing by `BlockShape.indexEquiv`). For the
height, \(\lVert m\rVert_H\le\lVert T\rVert_H\le\lVert h\rVert_H\lVert k^{-1}\rVert_H
\le(N+1)\lVert h\rVert_H\); for \(c_0<0\) the height factor is at most
\(1\).

`exists_abs_le_sphericalWeight S`: there is \(K\) such that every \(h\)
with \(hS^{-1}\) lower unitriangular satisfies
\[
|\Phi(h)|\le K\,\varphi_{e+\max(c_0,0)f}(h),\qquad f_p=N(p+1).
\]
This combines `abs_le_of_majorant` with the height bound
`HeightBound.exists_unitHeight_le` of
`Langlands.Representation.NormalizedIntertwining.Archimedean.IntertwiningHeightBound`,
\(\lVert h\rVert_H\le C\varphi_f(h)\), and `sphericalWeight_smul`,
`sphericalWeight_add`; \(K=((N+1)|C|)^{\max(c_0,0)}\).

## The integrand in inversion coordinates

Let \(\tau\) be a permutation of the coordinates, \(P\) its permutation
matrix, \(D\) the diagonal sign matrix `titsSign` and
\(W=PD=t(\tau)\) its Tits lift `titsLift`.

- `titsSign_conj_apply`: the \((i,j)\) entry of \(D^{-1}P^{-1}nPD\) is
  \(\pm n_{\tau i,\tau j}\).
- `titsSign_conj_lower`: for \(n\in U\cap\tau U^-\tau^{-1}\)
  (`inversionUnipotent F τ`), \(D^{-1}P^{-1}nPD\) is lower unitriangular.

## The root condition

`rootCondition_blockExponent`: on \(\mathrm{GL}_{m+1}\), if
\(\lambda_i-\lambda_j>(m+1)+c_1(m+1)^2\) with \(c_1=\max(c_0,0)\) on every
inversion of \(\sigma\), then \(e=\texttt{blockExponent }F\,B\,\lambda+c_1f\)
satisfies the root condition `PositiveIntertwining.RootCondition` of
\(\tau=B.\mathrm{blockPermutation}\,\sigma^{-1}\): for \(i<j\) with
\(\tau j<\tau i\),
\[
d\,(j-i)<e_i-e_j,\qquad d=[F:\mathbb R].
\]
Such a pair is an inversion of the refined permutation on the singleton
shape, so \((b(i),b(j))\) is an inversion of \(\sigma\)
(`mem_permutationInversions_of_singletonPermutation`). With
\(\delta=j-i\in(0,m+1]\), \(e_i-e_j=d(\lambda_{b(i)}-\lambda_{b(j)})
+d(\rho_{b(i)}-\rho_{b(j)})-c_1(m+1)\delta\), where the \(\rho\)-term is
nonnegative by `blockHalfExponent_antitone`, and
\(d\delta+c_1(m+1)\delta\le d\bigl((m+1)+c_1(m+1)^2\bigr)<d(\lambda_{b(i)}-\lambda_{b(j)})\)
since \(d\ge1\).

## Integrability in inversion coordinates

`integrable_titsLift_inversionCoordinates`: if \(e\) above satisfies the
root condition of \(\tau\), then for a continuous \(\Phi\) satisfying the
majorant hypothesis,
\(X\mapsto\Phi(W^{-1}\,n_\tau(X)\,g)\) is integrable for the product of
\(\mu\) over the inversion roots of \(\tau\), where \(n_\tau(X)\) is the
element of \(U\cap\tau U^-\tau^{-1}\) with inversion coordinates \(X\)
(`inversionCoordinates`). Put \(S=D^{-1}P^{-1}g\). Then
\(W^{-1}n_\tau(X)\,g\,S^{-1}=D^{-1}P^{-1}n_\tau(X)PD\) is lower
unitriangular, so `exists_abs_le_sphericalWeight` gives
\(|\Phi(W^{-1}n_\tau(X)g)|\le K\varphi_e(W^{-1}n_\tau(X)g)
=K\varphi_e(P^{-1}n_\tau(X)g)\) (by `sphericalWeight_diagonal_mul`). The
lower integral of the norm is therefore at most \(|K|\) times the positive
intertwining integral `PositiveIntertwining.positiveIntegral μ τ φ_e g`,
which is finite by `PositiveIntertwining.positiveIntegral_spherical_lt_top`.
The integrand is continuous, hence strongly measurable.

## The theorem

`intertwiningMajorantIntegrabilityFor F` proves
`IntertwiningMajorantIntegrabilityFor F` for every `RCLike` field \(F\)
with a Borel σ-algebra. The integrand is first rewritten in the inversion
coordinates of \(\tau=B.\mathrm{blockPermutation}\,\sigma^{-1}\) by
`integrable_inversionRadical_iff` of
`Langlands.Representation.NormalizedIntertwining.Archimedean.TransferCombinatorics`;
\(w_\sigma\) is by definition the Tits lift of \(\tau\).

- \(N=0\): there are no inversion roots, the product measure is a Dirac
  measure on the single point, and the integrand is integrable.
- \(N=m+1\): take \(c=(m+1)+\max(c_0,0)(m+1)^2\) and combine
  `rootCondition_blockExponent` with
  `integrable_titsLift_inversionCoordinates`.

`intertwiningMajorantIntegrability` is the pair of the instances
\(F=\mathbb R\) and \(F=\mathbb C\).
