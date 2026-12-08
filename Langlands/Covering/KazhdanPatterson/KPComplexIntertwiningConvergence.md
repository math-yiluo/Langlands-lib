# Proposition I.6.1 of Kazhdan–Patterson over ℂ

`kpComplexIntertwiningConvergence` proves `KPComplexIntertwiningConvergenceStatement`: the first
assertion of Proposition I.6.1 of Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), printed p. 102, for the principal series of \(\mathrm{GL}_r(\mathbb C)\). For every
\(r\), \(k\in\mathbb Z^r\) and permutation \(\sigma\) with permutation matrix \(w\), and \(s\)
in `kpComplexIntertwiningRegion σ` (\(\operatorname{Re}(s_i-s_j)>0\) for \(i<j\) with
\(\sigma(j)<\sigma(i)\)):

1. for \(f\) in the principal series of \((k,s)\) the integrand \(x\mapsto f(w^{-1}n(x)g)\) of
   \(I_wf(g)\) = `kpComplexIntertwiningIntegral σ f g` is integrable, and \(I_wf\) lies in the
   principal series of \((k\circ\sigma^{-1},s\circ\sigma^{-1})\);
2. for a flat family \(F\) (`IsKPComplexFlatFamily k F`) and every \(g\),
   \(s\mapsto I_w(F_s)(g)\) is holomorphic on the region.

Integrability and smoothness of \(I_wf\) are `integrable_kpComplexIntertwiningIntegrand` and
`contMDiff_kpComplexIntertwiningIntegral` of `KPComplexIntertwiningDomination`. This module proves
the covariance of \(I_wf\) under the upper triangular Borel subgroup and the holomorphy. The
covariance is proved for simple reflections by an explicit change of variables and extended to
all permutations through the factorisation of length-additive products, rather than by a change
of variables on \(N^*(w)\) for general \(w\).

## The identity and products

The lemmas of this section are private to the module.

- \(I_1f=f\): for the identity permutation the inversion-root index set is empty, so the
  coordinate space consists of the single empty tuple, carrying the unit Dirac measure; the
  inverse chart sends it to the identity matrix.
- For a length-additive product, \(\ell(w_1w_2)=\ell(w_1)+\ell(w_2)\)
  (`permutationInversionCount`), continuous \(f\), and \(g\) at which the integrand of
  \(I_{w_1w_2}f\) is integrable: \(I_{w_1w_2}f(g)=I_{w_1}(I_{w_2}f)(g)\). The product map of
  coordinates is measure preserving (`inversionProduct_measurePreserving` of
  `Langlands.Group.GL.InversionUnipotentHaar`), and Fubini's theorem applies.
- For a length-additive product, \(s\) in the region of \(w_1w_2\) lies in the region of \(w_2\),
  and \(s\circ w_2^{-1}\) in the region of \(w_1\) (`isInversionRoot_mul_iff`,
  `lt_of_isInversionRoot_of_add` of `Langlands.Group.GL.InversionRoots`, applied to
  \(w_2^{-1}w_1^{-1}\)).

## Simple reflections

Let \(r=m+1\), \(j'=j+1\), \(\tau\) = `simpleReflection j j'` (the transposition of \(j,j'\)),
\(P\) its permutation matrix and \(T(c)=1+cE_{jj'}\) (`PositiveSpherical.transvectionUnit`).

- `integral_comp_add_mul_complex`: for an additive Haar measure \(\mu\) on \(\mathbb C\) and
  \(\lambda\ne0\), \(\int\varphi(t+\lambda c)\,d\mu(c)=\lVert\lambda\rVert^{-2}\int\varphi\,d\mu\)
  (the real determinant of multiplication by \(\lambda\) is \(\lVert\lambda\rVert^2\),
  `abs_det_mulLeft`).
- `kpComplexIntertwiningIntegral_simpleReflection`:
  \(I_\tau f(g)=\int_{\mathbb C}f(P^{-1}T(c)\,g)\,d\mu(c)\), with \(\mu\) =
  `complexStandardMeasure` (`inversionCoordinates_symm_simpleReflection`).
- `kpComplexIntertwiningIntegral_simpleReflection_iwasawa`: for \(f\) in the principal series of
  any family of characters \(\chi\),
  \[
  I_\tau f(\mathrm{diag}(a)\,u\,g)=\chi(a\circ\tau)\,\lVert a_j^{-1}a_{j'}\rVert^{-2}\,I_\tau f(g).
  \]
  With \(c'=a_j^{-1}a_{j'}c\) and \(t=u_{jj'}+c'\), the matrix
  \(v=T(c')\,u\,T(t)^{-1}\) is upper unipotent with \(v_{jj'}=0\), so \(P^{-1}vP\) is upper
  unipotent, and
  \(P^{-1}T(c)\,\mathrm{diag}(a)\,u\,g=\mathrm{diag}(a\circ\tau)\,(P^{-1}vP)\,P^{-1}T(t)\,g\).
  The covariance of \(f\) and the change of variables \(c\mapsto u_{jj'}+a_j^{-1}a_{j'}c\) give
  the formula.
- `principalSeriesCharacter_simpleReflection`: if \(\chi'_{\tau(i)}=\chi_i\) for all \(i\), then
  \(\chi(a\circ\tau)\,\lVert a_j^{-1}a_{j'}\rVert^{-2}=\chi'(a)\) for the characters
  `principalSeriesCharacter` (including \(\delta^{1/2}\)): after reindexing by \(\tau\) the two
  products differ only in the exponents of \(\delta^{1/2}\) at \(j\) and \(j'\), which shift by
  \(\pm1\) since \(j'=j+1\).
- `kpComplexIntertwiningIntegral_simpleReflection_mem`: on the region of \(\tau\), \(I_\tau\)
  maps the principal series of \((k,s)\) into that of \((k\circ\tau^{-1},s\circ\tau^{-1})\).

## Covariance for all permutations

`kpComplexIntertwiningIntegral_mem_principalSeries`: on the region of \(\sigma\), \(I_w\) maps
the principal series of \((k,s)\) into that of \((k\circ\sigma^{-1},s\circ\sigma^{-1})\). The
proof is by strong induction on \(\ell(\sigma)\). For \(\sigma=1\), \(I_1f=f\); for \(r=0\) every
permutation is \(1\). Otherwise \(\sigma\) has a descent \(\sigma(j')<\sigma(j)\), \(j'=j+1\)
(`PositiveSpherical.exists_descent`); with \(\tau\) = `simpleReflection j j'`,
\(\sigma=(\sigma\tau)\tau\) with lengths adding and \(\ell(\sigma\tau)=\ell(\sigma)-1\)
(`PositiveSpherical.permutationInversionCount_descent`,
`permutationInversionCount_mul_simpleReflection`). Then \(I_\sigma f=I_{\sigma\tau}(I_\tau f)\),
the integrand of \(I_\sigma f\) being integrable on the region; \(I_\tau f\) lies in the principal
series of \((k\circ\tau^{-1},s\circ\tau^{-1})\), the parameter \(s\circ\tau^{-1}\) lies in the
region of \(\sigma\tau\), and the induction hypothesis applies, since
\((k\circ\tau^{-1})\circ(\sigma\tau)^{-1}=k\circ\sigma^{-1}\).

## Holomorphy

- `isOpen_kpComplexIntertwiningRegion`: the region is open.
- `exists_flatFamily_apply_eq_mul_exp`: for a flat family \(F\) and a point \(h\) there are
  \(A\in\mathbb C\) and a \(\mathbb C\)-linear form \(L\) on \(\mathbb C^r\) with
  \(F_s(h)=A\,e^{L(s)}\) for all \(s\). Writing \(h=\mathrm{diag}(a)\,u\,\kappa\) with
  \(\kappa\in U(r)\), \(F_s(h)=\chi_s(a)F_s(\kappa)=\chi_s(a)F_0(\kappa)\), and
  \(\chi_s(a)\) is a constant times
  \(\prod_i(\lVert a_i\rVert^2)^{s_i}=\exp\sum_i s_i\log\lVert a_i\rVert^2\).
- `differentiableOn_kpComplexIntertwiningIntegral`: for a flat family \(F\),
  \(s\mapsto I_w(F_s)(g)\) is complex differentiable on the region. For each \(x\) the integrand
  \(s\mapsto F_s(w^{-1}n(x)g)\) is \(A_xe^{L_x(s)}\), entire with convex norm, so
  `differentiableOn_integral_interior_of_convex_norm` of
  `Langlands.Analysis.SeveralComplex.ConvexIntegralDomain` gives holomorphy on the interior of
  the set of \(s\) where the integrand is integrable. That set contains the region
  (`integrable_kpComplexIntertwiningIntegrand`), and the region is open.

## The proposition

`kpComplexIntertwiningConvergence` assembles `integrable_kpComplexIntertwiningIntegrand`,
`kpComplexIntertwiningIntegral_mem_principalSeries` and
`differentiableOn_kpComplexIntertwiningIntegral`.
