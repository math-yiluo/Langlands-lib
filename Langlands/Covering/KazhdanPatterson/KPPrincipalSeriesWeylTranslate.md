# Weyl-translate genuine principal series are isomorphic

The module `Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesWeylTranslate`
proves `KPPrincipalSeriesWeylTranslateStatement` (stated in
`Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesIrreducibilityInputStatements`):
for the positive-rank parameter-\(c\) Kazhdan–Patterson cover
\(\sigma\) of \(\mathrm{GL}_r(F)\) with its normalized diagonal formula, every
open local splitting \(D\) and faithful coefficient character \(\varepsilon\),
let \(\omega_1',\omega_2'\) be two continuous genuine characters of the same
maximal abelian subgroup \(\Omega\) of the covered torus, with restrictions
\(\omega_1,\omega_2\) to the centre of the covered torus. Suppose that for
every \(i<j\) the root character
\(\omega_{1,ij}\) = `kpRootPowerCharacter σ H c n hA hσ ω₁ i j` differs from
the absolute value character `kpAbsoluteValueCharacter F` and from its
inverse, and that \(\omega_2\) = `kpWeylTwist σ hg ω₁` for a lift \(g\) of the
permutation matrix of some \(w\). Then the genuine principal series
`kpGenuinePrincipalSeries` induced from \(\omega_1'\) and from \(\omega_2'\)
are isomorphic. The two characters \(\omega_1',\omega_2'\) on \(\Omega\) are
arbitrary apart from these conditions; only their central restrictions are
related.

The theorem `kpPrincipalSeriesWeylTranslate` applies
`kpPrincipalSeriesWeylTranslate_of_simple`
(`Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesWeylTranslateReduction`),
which reduces the statement to adjacent transpositions, to the rank-one case
`kpSimpleWeylTranslate : KPSimpleWeylTranslateStatement`. The rest of the module
proves the rank-one case.

## Notation

\(\widetilde G\) is the extension of \(\mathrm{GL}_{m+1}(F)\) by a central
cocycle \(\sigma\) with values in \(\mu_n(F)\), where \(F\) is a
non-archimedean local field and \((n:F)\neq0\). \(P\) is a genuine principal
series datum (`KPPrincipalSeriesCharacter`) with central character
\(\omega\), \(k'=k+1\), and \(g\in\widetilde G\) lies over the permutation
matrix of the transposition of \(k\) and \(k'\). The cocycle restricts on the
diagonal torus to `torusPairing H c` for a bimultiplicative \(H\)
(hypothesis `hσ`), and \(\mu_n(F)\) is killed by \(n\) (hypothesis `hA`).
\(\chi_\alpha\) = `kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k'`
is the root character, and \(S_f\) = `scalarValue` is the scalar value
function of a vector \(f\) of the principal series \(V(P)\).

## Results

- `KPPrincipalSeriesCharacter.kpRootPowerCharacter_weylTwist_simple`: the root
  character of the twist `P.weylTwist hg` at \((k,k')\) is \(\chi_\alpha^{-1}\).
  This is `kpRootPowerCharacter_weylTwist` followed by
  `kpRootPowerCharacter_swap`.
- `KPPrincipalSeriesCharacter.exists_scalarValue_comp_eq_ne_zero`: let \(\mu\)
  be an additive Haar measure on \(F\). Let \(A:V(P)\to V(P^g)\) be an
  intertwiner whose scalar values are those of the regularized operator
  `regularizedSimpleScalar` of \(P\) and \(g\), and
  \(B:V(P^g)\to V((P^g)^{g^{-1}})\) one whose scalar values are those of the
  regularized operator of \(P^g\) and \(g^{-1}\). Under the hypotheses of
  `exists_compositeSimpleScalar_eq_ne_zero`
  (`Langlands.Covering.KazhdanPatterson.KPSimpleKernelExplicit`), there is
  \(C\neq0\) with \(S_{B(A f)}=C\,S_f\) for all \(f\). The proof rewrites the
  scalar values of \(B(Af)\) by `regularizedSimpleScalar_of_scalarValue_eq`
  into the composite `compositeSimpleScalar`, and applies
  `exists_compositeSimpleScalar_eq_ne_zero`.
- `KPPrincipalSeriesCharacter.nonempty_principalSeries_iso_weylTwist_simple`:
  suppose that \(H\) is skew (\(H(b,a)=H(a,b)^{-1}\)), that its left radical
  \(\{a : H(a,b)=1\ \forall b\}\) is the group of \(n\)-th powers, that the
  canonical coroot lift at \((k,k')\) has the cocycle defect of the section
  (`KPCorootSectionDefect`), and that \(F\) contains a primitive \(n\)-th root
  of unity. If \(\chi_\alpha\) is neither `kpAbsoluteValueCharacter F` nor its
  inverse, then \(V(P)\cong V(P^g)\).
- `skew_of_hilbert`, `forall_eq_one_iff_of_hilbert`: the Hilbert symbol
  `KTheory.hilbertNormResiduePairing hζ` and its inverse are skew
  (from `inverseHilbertPairing_mul_swap`), and their left radical is the group
  of \(n\)-th powers
  (`Covering.BrylinskiDeligne.LocalTorusCover.hilbertNormResidue_left_eq_one_iff`).
- `kpSimpleWeylTranslate`: the rank-one statement
  `KPSimpleWeylTranslateStatement`.
- `kpPrincipalSeriesWeylTranslate`: the target statement
  `KPPrincipalSeriesWeylTranslateStatement`.

## Proof of the rank-one isomorphism

The proof of `nonempty_principalSeries_iso_weylTwist_simple` splits into two
cases.

- If the Weyl twist `kpWeylTwist σ hg` fixes \(\omega\), then \(P\) and
  \(P^g\) have the same central character, and
  `KPPrincipalSeriesCharacter.nonempty_principalSeries_iso` gives the
  isomorphism.
- Otherwise \(\chi_\alpha\neq1\). Indeed, if \(\chi_\alpha=1\), the coordinate
  power characters of \(\omega\) at \(k\) and \(k'\) agree
  (`kpRootPowerCharacter_apply_eq_div`), and then `kpWeylTwist_eq_self_iff`
  says that the twist fixes \(\omega\). With \(\mu\) the additive Haar measure
  `Measure.addHaar` for the Borel structure of \(F\),
  `exists_regularized_simple_intertwiner` gives three intertwiners with the
  scalar values of the regularized operators: \(A\) for \(P\) and \(g\), \(B\)
  for \(P^g\) and \(g^{-1}\), and \(A_2\) for \((P^g)^{g^{-1}}\) and \(g\).
  The double twist \((P^g)^{g^{-1}}\) equals \(P\)
  (`weylTwist_weylTwist_inv`), so `exists_intertwiner_of_eq` gives an
  intertwiner \(T:V((P^g)^{g^{-1}})\to V(P)\) preserving scalar values.
  - The composite at \(P\) and \(g\): by `exists_scalarValue_comp_eq_ne_zero`,
    \(S_{B(Af)}=C\,S_f\) with \(C\neq0\).
  - The composite at \(P^g\) and \(g^{-1}\): the twist by \(g^{-1}\) moves the
    central character of \(P^g\), since the double twist is \(P\). Its root
    character is \(\chi_\alpha^{-1}\), which is again not \(1\), not
    \(|\cdot|\) and not \(|\cdot|^{-1}\). So
    `exists_scalarValue_comp_eq_ne_zero` gives \(S_{A_2(Bh)}=C'\,S_h\) with
    \(C'\neq0\).

  The second composite makes \(B\) injective, since scalar values determine a
  vector (`scalarValue_injective`). The first makes \(B\) surjective: for
  \(v\) in the target, \(B\bigl(C^{-1}A(Tv)\bigr)\) has scalar values
  \(C^{-1}C\,S_{Tv}=S_v\). So \(B\) is a bijective intertwiner
  \(V(P^g)\to V((P^g)^{g^{-1}})\) (`IntertwiningMap.ofBijective`, made an
  isomorphism of smooth representations by `SmoothRep.mkIso`). Composed with
  the isomorphism \(V((P^g)^{g^{-1}})\cong V(P)\) of
  `nonempty_principalSeries_iso`, its inverse gives \(V(P)\cong V(P^g)\).

## Proof of the rank-one statement

`kpSimpleWeylTranslate` takes the data of `KPSimpleWeylTranslateStatement`.
The rank is positive since it has a position \(i\), so it is \(m+1\). The
coroot defect hypothesis at \((i,i+1)\) holds for the parameter-\(c\) cover by
`steinbergKPCocycle_corootSectionDefect`
(`Langlands.Covering.KazhdanPatterson.KPSteinbergCorootDefect`). The symbol
\(H\) is the Hilbert symbol or its inverse, so the two Hilbert symbol results
supply skewness and the radical, and the chosen element of
`primitiveRoots n F` is a primitive \(n\)-th root of unity. Then
`nonempty_principalSeries_iso_weylTwist_simple` applies.

## Relation to the source

Kazhdan and Patterson (*Metaplectic forms*, Corollary I.2.8, printed p. 71)
deduce \(V(\omega')\cong V({}^{w}\omega')\) from Theorem I.2.6, the
composition law of the renormalized intertwining operators. Their proof
(printed pp. 67–71) reduces to a simple reflection, where by their
Proposition I.2.2 the composite \(I_sI_s\) of the two operators is a multiple
of the identity, and computes that multiple. This module follows the same
plan for the isomorphism alone. The operators are the regularized intertwining
integrals of `Langlands.Covering.KazhdanPatterson.KPRegularizedIntertwiner`.
Their composite is a nonzero scalar by
`Langlands.Covering.KazhdanPatterson.KPSimpleKernelExplicit`. The operator for
\(g^{-1}\) is then bijective, which is the isomorphism. The normalization of
the operators and the general composition law of Theorem I.2.6 are not used.

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), 35–142, [doi:10.1007/BF02698770](https://doi.org/10.1007/BF02698770).
