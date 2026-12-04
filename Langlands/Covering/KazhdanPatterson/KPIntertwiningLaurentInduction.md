# Laurent dependence of the pole-cleared standard scalar integrals

Let \(F\) be a nonarchimedean local field, \(\widetilde G\) the extension of
\(\mathrm{GL}_{m+1}(F)\) by a central cocycle \(\sigma\) with values in
\(\mu_n(F)\), \((n:F)\ne0\), whose values on the diagonal torus are given by
`torusPairing H c`, with a local splitting \(D\). Let \(\varpi\) be a
uniformizing element, \(P\) a datum (`KPPrincipalSeriesCharacter`), \(P_z\)
its unramified twists (`KPPrincipalSeriesCharacter.unramifiedTwist`, written
\(\mathcal T\,P\,z\) in the Lean source) and \(S_z\) the unramified section
isomorphism `KPPrincipalSeriesCharacter.unramifiedSectionEquiv` from the
principal series of \(P\) to that of \(P_z\).

This module proves that for a permutation \(w\) with a lift \(g\) of its
permutation matrix, a vector \(f\) and a point \(x\), the standard scalar
integral of \(S_zf\), multiplied by the product of the reciprocal Euler
factors of the roots inverted by \(w\), is a finite Laurent polynomial in
\(z\) on the convergence chamber. This is the polynomial dependence behind
Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
Proposition I.2.3(b) and the continuation on p. 66 (PDF p. 33). As in the
convergence proof of the source (pp. 63–65), the proof is an induction on
the length of \(w\) that splits off a simple reflection on the right.

## Inversions

- `permutationInversions_one`: the identity inverts no root.
- `permutationInversions_simpleReflection`: for \(k'=k+1\) the simple
  reflection \((k\,k')\) inverts exactly the root \((k,k')\).

## The coordinate integral

- `kpCoordinateIntegral D hn hg μF S x`: the integral
  \(\int S(g^{-1}a\,x)\,da\) over the lifted inversion subgroup for the
  coordinate measure `kpInversionMeasure` built from the additive Haar
  measure \(\mu_F\) (module
  `Langlands.Covering.KazhdanPatterson.KPIntertwiningCoordinates`).
- `kpCoordinateIntegral_one`: for a lift of the identity it is
  \(S(g^{-1}x)\); the lift of the coordinates is trivial and the product
  measure over the empty index set is a point mass.

## Root characters, factors and chambers under a simple reflection

Write \(\omega_{z,ij}\) for the twisted root characters
`kpUnramifiedRootCharacters` of \(P\) at \(z\), and \(P^{g}\) for the Weyl
pullback `KPPrincipalSeriesCharacter.weylTwist`.

- `kpUnramifiedRootCharacters_weylTwist`: the root characters of the Weyl
  pullback along \(w\) at \(z\circ w^{-1}\) are those of \(P\) at \(z\) at
  the roots transported by \(w^{-1}\). This combines
  `kpRootPowerCharacter_unramifiedTwist`, the central character of the Weyl
  pullback and `kpRootPowerCharacter_weylTwist`.
- `kpIntertwiningRegularizingFactor_mul_simpleReflection`: if
  \(\ell(w_1s)=\ell(w_1)+\ell(s)\) for a simple reflection \(s=(k\,k')\)
  with lift \(g_2\), then the regularizing factor of \(w_1s\) at \(z\) is
  \(\mathrm{kpInverseTateFactor}(\varpi,\omega_{z,kk'})\) times the
  regularizing factor of \(w_1\) for \(P^{g_2}\) at \(z\circ s^{-1}\). The
  inversion set of \(w_1s\) is the disjoint union of \(\{(k,k')\}\) and the
  image of that of \(w_1\) under \(s\)
  (`GeneralLinear.permutationInversions_mul_of_length_additive`).
- `comp_symm_mem_kpUnramifiedConvergenceChamber`: if \(s\) is a descent of
  \(w_1s\) and \(z\) is in the convergence chamber of \(P\) for \(w_1s\),
  then \(z\circ s^{-1}\) is in the chamber of \(P^{g_2}\) for \(w_1\).
- `powerRootCondition_of_mem_kpUnramifiedConvergenceChamber`: on the chamber
  for \(w\), the twist \(P_z\) satisfies the power root condition at
  \(\varpi\), so the standard integral converges; this is
  `KPPrincipalSeriesCharacter.powerRootCondition_of_norm` of the module
  `KPIntertwiningConvergenceProof`.

## Laurent functions from unramified sections

Let \(\Phi_z\) be the unramified multiplier `kpUnramifiedMultiplier`.

- `kpUnramifiedMultiplier_inv_eq`: \(\Phi_z(y)^{-1}=\prod_i z_i^{-e_i}\),
  where \(e\) is the Iwasawa exponent of the projection of \(y\).
- `isFiniteLaurentOn_unramifiedScalarValue`: the scalar value of \(S_zf\)
  at a fixed point \(y\) is \(\Phi_z(y)\,S_f(y)\), a Laurent monomial times
  a constant.
- `isFiniteLaurentOn_multiplier_inv_comp`: \(z\mapsto\Phi_{z\circ\pi}(y)^{-1}\)
  is a finite Laurent function, for a permutation \(\pi\).

## The induction

`isFiniteLaurentOn_regularizedCoordinateIntegral`: for every additive Haar
measure \(\mu_F\), every \(w\), \(P\), lift \(g\), vector \(f\) and point
\(x\), the function
\[
z\mapsto \mathrm{kpIntertwiningRegularizingFactor}(\varpi,w,\omega_z)\cdot
  \int S_{S_zf}\bigl(g^{-1}a\,x\bigr)\,da
\]
is a finite Laurent function on `kpUnramifiedConvergenceChamber` for \(w\).

The proof is by strong induction on the length \(N\) of \(w\), for all
\(P\), \(g\), \(f\) and \(x\) at once.

- For \(w=1\) the factor is \(1\) and the integral is the scalar value of
  \(S_zf\) at \(g^{-1}x\).
- Otherwise choose a descent \(s=(k\,k')\) of \(w\)
  (`GeneralLinear.PositiveSpherical.exists_descent`) and write \(w=w_1s\)
  with \(\ell(w_1)=N-1\), and \(g=g_1g_2\) with \(g_2\) a lift of \(s\). Take
  an open subgroup \(K\) inside the preimage of \(\mathrm{GL}_{m+1}(\mathcal O)\)
  on which \(S_f\) is right invariant, so that every \(S_zf\) is right
  \(K\)-invariant (`kpUnramifiedMultiplier_mul_integral`), and finitely
  many points \(X\) and vectors \(e_{x'}\) of the principal series of
  \(P^{g_2}\) interpolating its \(K\)-fixed vectors
  (`KPPrincipalSeriesCharacter.exists_scalarValue_interpolation`).

  Fix \(z\) in the chamber. The rank-one integral for \(s\) converges and
  is realized by an intertwiner \(I_2\)
  (`KPPrincipalSeriesCharacter.exists_hasKPIntertwiningIntegral_simple` of
  the module `KPSimpleIntertwiner`); the integral for \(w_1\) on the Weyl
  pullback is realized by an intertwiner \(I_1\)
  (`exists_hasKPIntertwiningIntegral_coordinate` of the module
  `KPIntertwiningConvergenceProof`). The composition formula
  `hasKPIntertwiningIntegral_comp_succ` (module
  `KPIntertwiningCompositionProof`) writes the integral for \(w\) as the
  integral for \(w_1\) of the scalar function
  \(\Psi=S_{I_2(S_zf)}\), and \(\Psi(y)=\mathrm{simpleScalar}(P_z,S_zf,y)\)
  by `integral_kpInversionMeasure_simple`. The function \(\Psi\) is
  invariant on the left under the lifted upper unipotent group, right
  \(K\)-invariant, and covariant under the torus with the character of
  \((P_z)^{g_2}\), which is the character of \(P^{g_2}\) times the unramified
  torus character at \(z\circ s^{-1}\)
  (`kpUnramifiedTorusCharacter_torusPermutationConj`). So
  `KPPrincipalSeriesCharacter.exists_scalarValue_eq_multiplier_mul` gives a
  vector \(v\) of the principal series of \(P^{g_2}\) with
  \(\Psi=\Phi_{z\circ s^{-1}}\,S_v\); thus \(\Psi\) is the scalar function of
  the unramified section of \(v\) at \(z\circ s^{-1}\)
  (`unramifiedSectionEquiv_scalarValue`). The vector \(v\) is \(K\)-fixed,
  so
  \[
  v=\sum_{x'\in X}S_v(x')\,e_{x'},\qquad
  S_v(x')=\Phi_{z\circ s^{-1}}(x')^{-1}\,\mathrm{simpleScalar}(P_z,S_zf,x').
  \]
  The integral for \(w_1\) is linear in the vector (it is the scalar value
  at \(x\) of the image under an intertwiner), so the regularized integral
  for \(w\) equals
  \[
  \sum_{x'\in X}\Phi_{z\circ s^{-1}}(x')^{-1}\cdot
    \Bigl(\mathrm{kpInverseTateFactor}(\varpi,\omega_{z,kk'})\,
      \mathrm{simpleScalar}(P_z,S_zf,x')\Bigr)\cdot
    \Bigl(\text{regularized integral for }w_1,\ P^{g_2},\ e_{x'}
      \text{ at }z\circ s^{-1}\Bigr),
  \]
  using `kpIntertwiningRegularizingFactor_mul_simpleReflection`.

  The first factor is a finite Laurent function by
  `isFiniteLaurentOn_multiplier_inv_comp`, the second by the rank-one result
  `KPPrincipalSeriesCharacter.isFiniteLaurentOn_simpleScalar` (module
  `KPSimpleLaurent`), and the third by the induction hypothesis for
  \(w_1\) composed with \(z\mapsto z\circ s^{-1}\)
  (`IsFiniteLaurentOn.comp_perm`, `comp_symm_mem_kpUnramifiedConvergenceChamber`).
  The points \(X\) and vectors \(e_{x'}\) do not depend on \(z\), so the
  finite sum is a finite Laurent function on the chamber.
