# The Iwasawa decomposition of the cover with its lifted integral subgroup

Let \(\sigma\) be a central `rootsOfUnity n F`-valued cocycle on \(\mathrm{GL}_r(F)\), with
extension \(\widetilde G\). Let \(D\) be a local splitting that satisfies
`IsKPNormalizedIntegralSplitData`. This is the normalized integral splitting of
Kazhdan–Patterson §0.1 (Proposition 0.1.3). Its domain is \(K=\mathrm{GL}_r(\mathcal O_F)\)
and it agrees with the distinguished section on integral diagonal and permutation matrices.
On the integral upper unipotent matrices it lands in the lifted unipotent radical. Write
\(K^*\) for `D.lift.range`. Let \(T\) be `kpParabolicTriple σ D hn (singletons r)`, the
preimage \(P^*\) of the upper triangular Borel subgroup with Levi factor the covered torus
\(\widetilde H\) and the lifted unipotent radical. This module checks the hypotheses of
`ClosedSemidirect.fixedVectorsEvalEquiv` for \(T\) and \(K^*\). It then specializes that
equivalence to the genuine principal series `KPPrincipalSeriesCharacter.principalSeries`.

## Results

- `mem_integralSubgroup_of_mem_range_map`: an invertible matrix over \(\mathcal O_F\),
  viewed over \(F\), lies in `GeneralLinearGroup.integralSubgroup`.
- `kpLiftOpenSubgroup`: \(K^*\) as an open subgroup of \(\widetilde G\) (open because the
  lift is an open embedding).
- `exists_mem_kpParabolic_mul_mem_lift`: for \(r>0\), \(\widetilde G=P^*K^*\). The
  Library's Iwasawa decomposition `GeneralLinear.Iwasawa.exists_upperTriangular_mul`
  writes the projection of \(g\) as \(bk\) with \(b\) upper triangular and \(k\) integral.
  Then \(g\,D(k)^{-1}\) projects to \(b\) and so lies in \(P^*\).
- `eq_of_mem_kpParabolicRadical_of_projection_eq`: two elements of the lifted radical
  with the same projection are equal, since the radical meets the Levi factor trivially.
- `kpParabolicProjection_mem_lift`: the Levi component of an element \(p\in P^*\cap K^*\)
  lies in \(K^*\). Write \(p=um\) with \(u\) in the radical and \(m\) in the covered
  torus, and let \(t_i\) be the \(i\)-th diagonal entry of the projection of \(m\), a
  diagonal matrix. Since the projection of \(u\) is upper unipotent, \(t_i\) is the
  \(i\)-th diagonal entry of the projection of \(p\), and \(t_i^{-1}\) is the \(i\)-th
  diagonal entry of the inverse of that projection. Both entries are integral because
  the projection of \(p\) lies in \(\mathrm{GL}_r(\mathcal O_F)\), so \(t_i\) is a unit of
  \(\mathcal O_F\). Hence the projection of \(m\) lies in \(K\), and so does the projection
  of \(u\). By the unipotent clause of the normalized splitting, \(D\) of the projection of
  \(u\) lies in the radical, so it equals \(u\). Therefore \(m=u^{-1}p\in K^*\).
- `kpTorusIntegralSubgroup`: the subgroup \(J=\widetilde H\cap K^*\) of the covered torus.
- `kpPrincipalSeriesFixedVectorsEquiv`: for \(r>0\) and every inducing datum \(P\),
  evaluation at the identity is a linear isomorphism
  \[
  V(P)^{K^*}\;\cong\;\tau_P^{\,J},
  \]
  where \(V(P)\) is the genuine principal series and \(\tau_P\) is its torus
  representation (the smooth induction from the inducing subgroup to \(\widetilde H\)).
  The principal series is the normalized induction of \(\tau_P\) for the trivial radical
  character, whose inflation is trivial. The compactness hypothesis is
  `IsKPNormalizedIntegralSplitData.compact_open`.
  `kpPrincipalSeriesFixedVectorsEquiv_apply` records that the image of \(v\) is the
  function \(v(1)\) on \(\widetilde H\).

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
§0.1, pp. 38–44, and the proof of Lemma I.1.3, p. 60. That proof uses the covering
\(\widetilde G=\bigcup_\eta \widetilde B_*\,\eta\,K^*\), where
\(\widetilde B_*=\widetilde H_*N^*_+\) (p. 58) and \(\eta\) runs through a set of
representatives of \(\widetilde H_*\backslash\widetilde H\). The decomposition
\(\widetilde G=P^*K^*\) proved here is a reformulation of that covering: since
\(P^*=U\widetilde H\), it says \(\widetilde G=\bigcup_\eta U\eta K^*\) with \(\eta\) running
through all elements of the covered torus \(\widetilde H\).
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
