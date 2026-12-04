# The spherical line of a genuine unramified principal series

This module proves the representation-theoretic part of Kazhdan–Patterson, Lemma I.1.3.
Let \(K^*\) be `D.lift.range` for a normalized integral splitting `D`
(`IsKPNormalizedIntegralSplitData`). Let \(J=\widetilde H\cap K^*\) be
`kpTorusIntegralSubgroup σ D` in the covered torus \(\widetilde H\). For an inducing datum
\(P\) (`KPPrincipalSeriesCharacter`), \(\tau_P\) = `P.torusRepresentation` is the smooth
induction of the inducing character \(\theta_P\) from the maximal commutative subgroup
\(\Omega_P\) to \(\widetilde H\). Its vectors are functions \(\varphi\) on \(\widetilde H\)
with \(\varphi(yx)=\theta_P(y)\varphi(x)\) for \(y\in\Omega_P\).

## Transfer between inducing data

- `KPPrincipalSeriesCharacter.nonempty_torusRepresentation_equiv`: if \(n\ne 0\) in \(F\)
  and two inducing data \(P,P'\) have the same central character, then \(\tau_P\) and
  \(\tau_{P'}\) are equivalent representations. The covered torus is of Heisenberg type
  (`isHeisenbergType_leviPreimage_singletons`), and a maximal commutative subgroup is
  Lagrangian (`isLagrangian_of_isMaximalCommutative`). `smoothInducedLagrangianEquiv`
  identifies each \(\tau_P\) with the Library's induced Lagrangian model. By the
  Stone–von Neumann theorem `nonempty_equiv_stoneVonNeumannRepresentation_of_isLagrangian`,
  that model depends only on the central character. This is the independence of the
  choice of maximal isotropic subgroup and extension in §0.3 (p. 55).
- `KPPrincipalSeriesCharacter.rank_fixedVectors_torusRepresentation_eq`: consequently, for
  every subgroup \(J\) of the covered torus, \(\tau_P^{\,J}\) and \(\tau_{P'}^{\,J}\) have the
  same rank (`fixedVectorsEquiv`).

## The canonical datum

The hypotheses fix the cocycle on diagonal matrices to be `torusPairing H c` and require
`H` to be skew. Let \(P\) satisfy `IsCanonicalTame`: \(\Omega_P\) is the tame inducing
subgroup and \(\theta_P\) is trivial on \(\Omega_P\cap K^*\).

- `mem_kpTameInducingSubgroup_of_mem_range`: every element of \(J\) lies in the tame
  inducing subgroup, since its coordinates are integral units.
- `KPPrincipalSeriesCharacter.torusFixedEval`: evaluation at the identity
  \(\tau_P^{\,J}\to\mathbb C\). `torusFixed_apply_mul_of_mem` and `torusFixed_mul_apply`
  record right \(J\)-invariance and left \(\theta_P\)-covariance of a fixed vector.
- `KPPrincipalSeriesCharacter.eq_zero_of_isCanonicalTame`: let \(\varphi\) be a function on
  \(\widetilde H\) that is right \(J\)-invariant and left \((\Omega_P,\theta_P)\)-covariant
  with \(\varphi(1)=0\). Then \(\varphi=0\). On \(\Omega_P\), covariance gives
  \(\varphi(y)=\theta_P(y)\varphi(1)=0\). If \(x\notin\Omega_P\), maximality gives
  \(y\in\Omega_P\) not commuting with \(x\). By `exists_mem_center_mul_torusSection`,
  \(y=zj\) with \(z\) central and \(j\) the lift of an integral diagonal matrix. So
  \(j\in J\cap\Omega_P\), \(\theta_P(j)=1\), and \(j\) does not commute with \(x\).
  Then \(xj=[x,j]\,jx\) with \([x,j]\) the image of a coefficient \(a\ne 1\)
  (`commutatorElement_mem_range_leviCoefficientInclusion`). Hence
  \(\varphi(x)=\varphi(xj)=\varepsilon(a)\varphi(x)\), and \(\varepsilon(a)\ne 1\) because
  the coefficient character is faithful. This is the consistency condition in the source's
  proof.
- `KPPrincipalSeriesCharacter.torusFixedEval_injective`: applying the previous result to
  the difference of two fixed vectors shows that evaluation at the identity is injective
  on \(\tau_P^{\,J}\).
- `KPPrincipalSeriesCharacter.exists_torusFixedEval_eq_one`: the function `lagrangianDelta`
  supported on \(\Omega_P\) and equal to \(\theta_P\) there is right \(J\)-invariant, because
  \(J\subseteq\Omega_P\) and \(\theta_P\) is trivial on \(J\). It is therefore a vector of
  \(\tau_P^{\,J}\) with value \(1\) at the identity.
- `KPPrincipalSeriesCharacter.torusFixedEval_bijective`: hence evaluation at the identity
  is a linear bijection \(\tau_P^{\,J}\to\mathbb C\).

## The principal series

Assume \(r>0\).

- `KPPrincipalSeriesCharacter.rank_fixedVectors_principalSeries_eq_one`: let \(P_0\) be
  canonical tame, and let \(P\) be any inducing datum with the same central character.
  Then the \(K^*\)-fixed vectors of the genuine principal series `P.principalSeries hn`
  have rank \(1\). By `kpPrincipalSeriesFixedVectorsEquiv` this rank is that of
  \(\tau_P^{\,J}\). It equals the rank of \(\tau_{P_0}^{\,J}\) by the transfer above, and
  that space is a line by `torusFixedEval_bijective`.
- `KPPrincipalSeriesCharacter.existsUnique_scalarValue_eq_one`: for canonical tame \(P\),
  exactly one \(K^*\)-fixed vector \(v\) has `P.scalarValue hn v 1 = 1`. The scalar value is
  \(v(1)\) evaluated at the identity of \(\widetilde H\), which is `torusFixedEval` of the
  image of \(v\) under `kpPrincipalSeriesFixedVectorsEquiv`. Uniqueness and existence follow
  from bijectivity. This vector is the source's \(v_0(\omega')\).

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §0.3,
pp. 52–56, for the Heisenberg-group representations, and §I.1, Lemma I.1.3 with its proof
and the following notation, p. 60.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
