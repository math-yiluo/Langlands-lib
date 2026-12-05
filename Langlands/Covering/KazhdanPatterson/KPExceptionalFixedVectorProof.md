# The unramified exceptional representation has a spherical vector: proof

The module `KPExceptionalFixedVectorProof` proves
`Langlands.KazhdanPatterson.KPExceptionalFixedVectorStatement` (Kazhdan–Patterson,
Theorem I.2.9(f)) as the theorem `kpExceptionalFixedVector`.

The argument is a reduction to three statements of the Library:

- `KPUnramifiedPrincipalSeriesStatement`, the canonical tame extension and
  Lemma I.1.3, proved by `kpUnramifiedPrincipalSeries`;
- `KPSphericalIntertwinerStatement`, Proposition I.2.4, proved by
  `kpSphericalIntertwiner`;
- `KPExceptionalImageStatement`, Theorem I.2.9(a), (b) and (e), proved by
  `kpExceptionalImage`.

`kpExceptionalFixedVector_of` takes proofs of these three statements, at
universe `u`, and returns a proof of `KPExceptionalFixedVectorStatement.{u}`.
`kpExceptionalFixedVectorAtCover_of` does the same at one fixed cover, from
the three per-cover statements `KPUnramifiedPrincipalSeriesAtCover`,
`KPSphericalIntertwinerAtCover` and `KPExceptionalImageAtCover`.
`kpExceptionalFixedVector` applies `kpExceptionalFixedVector_of` to the three
proofs above.

The exceptional root data enter through three imported lemmas, where
\(\pi\in F^\times\) has valuation order one and \(q\) is the residue
cardinality: `norm_kpRootPowerCharacter_lt_one_of_isKPExceptionalCharacter`
(at an exceptional central character the root character at \(i<j\),
which is \(|\cdot|_F^{\,j-i}\), has norm less than one at \(\pi\)),
`norm_kpAbsoluteValueCharacter_zpow_apply_of_ord_one` (the \(k\)-th power of
the absolute value character has norm \(q^{-k}\) at \(\pi\)) and
`isKPRegular_of_isKPExceptionalCharacter` (an exceptional central character
is regular, `IsKPRegular`).

## Proof at a fixed cover

Fix the splitting data \(D\) with lifted compact open subgroup \(K^*\), the
inducing datum \(P\) with exceptional, unramified, normalized central
character \(\omega\), a lift \(g\in K^*\) of the longest permutation
\(w_0\), a Haar measure \(\mu\) on the lifted inversion subgroup, and an
intertwiner \(I\) from the principal series \(V(P)\) to \(V({}^{g}P)\) that
satisfies `HasKPIntertwiningIntegral`. Let \(E\) be its image.

1. The unramified principal-series statement gives a canonical tame inducing
   datum \(P'\) with central character \(\omega\). Its central character is
   again exceptional, unramified and normalized.
2. Take the additive Haar measure \(\mu_F\) on \(F\) with its Borel
   structure and \(m=\mu_F(\mathcal O_F)\), which is positive and finite
   because \(\mathcal O_F\) is open and compact.
   `exists_kpIntertwiningNormalizedHaarMeasure` gives a Haar measure
   \(\mu'\) on the lifted inversion subgroup normalized by
   \(m^{\ell(w_0)}\). Let \(\pi\) be the uniformizer. For each inverted
   positive root \((i,j)\), \(i<j\), the root character is
   \(|\cdot|_F^{\,j-i}\), whose norm at \(\pi\) is less than one
   (`norm_kpRootPowerCharacter_lt_one_of_isKPExceptionalCharacter`): this is
   the convergence condition.
3. The spherical-intertwiner statement then gives that \({}^{g}P'\) is
   canonical, nonzero normalized \(K^*\)-fixed vectors \(v_0\in V(P')\) and
   \(v_0'\in V({}^{g}P')\), and \(I'v_0=s\,v_0'\) for every intertwiner
   \(I'\) realizing the integral with \(\mu'\). Here \(s\) is
   `kpSphericalIntertwiningScalar`, a product of factors
   \(m\,E(|\cdot|_F\chi_\alpha)/E(\chi_\alpha)\). Each factor is nonzero by
   `kpInverseTateFactor_ne_zero_of_norm_lt_one`, since \(\chi_\alpha(\pi)\)
   and \(|\pi|_F\chi_\alpha(\pi)\) have norm less than one; for the
   latter, \(\bigl||\pi|_F\bigr|=q^{-1}\le1\). The vector
   \(v_0'\) is nonzero because its scalar value at the identity is one.
4. The exceptional-image statement for \(P'\) and \(\mu'\) supplies such an
   intertwiner \(I'\), so \(I'v_0\neq0\). The same statement for \(P\) and
   \(\mu\) shows that \(E\) is irreducible, hence nontrivial as a simple
   module (`IsSimpleModule.nontrivial`), so \(I\neq0\).
5. `KPPrincipalSeriesCharacter.nonempty_principalSeries_iso` gives
   isomorphisms \(\Phi:V(P)\cong V(P')\) and
   \(\Psi:V({}^{g}P)\cong V({}^{g}P')\), the latter because Weyl twisting
   preserves equality of central characters
   (`KPPrincipalSeriesCharacter.centralCharacter_weylTwist`). Put
   \(T=\Psi\circ I\circ\Phi^{-1}\), a nonzero morphism
   \(V(P')\to V({}^{g}P')\).
6. \(P'\) and \({}^{g}P'\) have the same subgroup, since both are canonical,
   and \(\omega\) is regular by `isKPRegular_of_isKPExceptionalCharacter`. So
   `KPPrincipalSeriesCharacter.rank_hom_principalSeries_le_one` and
   `rank_le_one_iff` give a morphism \(f_0\) with \(I'=a f_0\) and
   \(T=b f_0\). From \(I'v_0\neq0\), \(f_0v_0\neq0\). From \(T\neq0\),
   \(b\neq0\). Hence \(Tv_0\neq0\).
7. Put \(v=\Phi^{-1}v_0\). It is \(K^*\)-fixed because \(\Phi^{-1}\) is an
   intertwiner, and \(Iv\neq0\) since \(\Psi(Iv)=Tv_0\neq0\). As \(I\) is
   an intertwiner, \(Iv\) is a nonzero \(K^*\)-fixed vector of \(E\).

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984). Theorem I.2.9 is on printed p. 72 (PDF p. 39); its proof ends on
printed p. 73 (PDF p. 40) with "Finally, f) is a corollary of Proposition
I.2.4". Proposition I.2.4 is on printed p. 63 (PDF p. 30), Proposition I.2.2
on printed p. 61 (PDF p. 28), and the canonical extension with Lemma I.1.3
on printed p. 60 (PDF p. 27). The Lean proof supplies the reduction from an
arbitrary inducing datum and intertwiner to the canonical ones, through the
isomorphism class of \(V(\omega')\) depending only on \(\omega\) (printed
p. 58, PDF p. 25) and the rank bound of Proposition I.2.2.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
