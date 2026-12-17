# The Kummer sequence of compatible roots

`Langlands.Geometry.proEtaleKummer` proves `ProEtaleKummerStatement` for
any scheme \(X\) and any positive integer \(\ell\) invertible on \(X\).
Write \([d]\) for the \(d\)-th power map on \(\mathbf G_m\), expressed in
Lean as `d • 𝟙 (gmSheaf X)` in the category of pro-étale abelian sheaves.
Let \(U\) be the limit of the tower of units with transition \([\ell]\),
and let \(T=\varprojlim_n\mu_{\ell^n}\). Denote the projections from
\(U\) and \(T\) by \(\pi_n\) and \(\rho_n\), respectively. The inclusions
\(i_n\colon\mu_{\ell^n}\hookrightarrow\mathbf G_m\) induce \(i\colon T\to U\).

## Maps to the finite sequences

The cone identity gives \([\ell]\circ\pi_{n+1}=\pi_n\) (`step`). Starting
with \([1]=\mathrm{id}\), induction gives the second of the identities
\[
  \pi_n\circ i=i_n\circ\rho_n,\qquad [\ell^n]\circ\pi_n=\pi_0.
\]
The first follows from `limMap_π`. These are `proj` and `level` in the
namespace `ProEtaleKummer`. They give the two commutative squares over the
finite Kummer sequence, with the identity on the rightmost copy of
\(\mathbf G_m\).

## The kernel

Suppose \(a\colon W\to U\) satisfies \(\pi_0\circ a=0\). By `level`,
\(\pi_n\circ a\) factors uniquely through the kernel of \([\ell^n]\).
Call this factor \(b_n\colon W\to\mu_{\ell^n}\) (`component`). For the
transition \(t_n\colon\mu_{\ell^{n+1}}\to\mu_{\ell^n}\),
`rootsOfUnityTransition_ι` and `step` give
\[
 i_n\circ t_n\circ b_{n+1}=[\ell]\circ\pi_{n+1}\circ a
    =\pi_n\circ a=i_n\circ b_n.
\]
Cancelling the monomorphism \(i_n\) makes the \(b_n\) a cone (`liftCone`),
hence gives a map \(b\colon W\to T\). By `proj`, \(i\circ b\) and \(a\)
agree after every \(\pi_n\), so they are equal. Conversely, any such
factorization must have \(\rho_n\circ b=b_n\) by cancellation of \(i_n\),
which determines \(b\). Thus `kernelLimit` proves the kernel property of
\(i\), giving both monicity and exactness at \(U\).

## Epimorphy onto the units

Positivity and invertibility of \(\ell\) enter in `epi`.
`AlgebraicGeometry.ProEtale.cartierProKummer_exact` at exponent \(\ell\)
makes every transition of the units tower an epimorphism. Repleteness for
abelian sheaves on the pro-étale site, in the form
`AlgebraicGeometry.Scheme.ProEt.epi_π_app_zero_of_epi_addCommGrpCat`,
then makes \(\pi_0\) an epimorphism of sheaves. Combining this with the
kernel property gives `shortExact` for
\[
  0\longrightarrow T\xrightarrow{i}U\xrightarrow{\pi_0}\mathbf G_m
    \longrightarrow 0.
\]
