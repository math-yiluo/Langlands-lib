# Proof of Theorem I.3.5 of Kazhdan–Patterson

The module `Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerDimensionProof` proves
`KPExceptionalWhittakerDimensionStatement` (module
`Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerDimensionStatement`) as the theorem
`kpExceptionalWhittakerDimension`, for every universe level `u`. This is Theorem I.3.5 of
D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), Section I.3,
printed p. 79: if \(|n| = 1\) and \(\omega\) is exceptional, the Whittaker functionals on the
exceptional representation \(V_0(\omega')\) form a space of dimension \(N\), the number of images in
\(\mathbb Z^{r+1}/\Lambda\) of the free orbits of the dot action of \(S_{r+1}\) on
\(\mathbb Z^{r+1}/n\mathbb Z^{r+1}\) (`kpFreeDotOrbitImageCount (r + 1) n c`).

The proof computes the transpose of the standard intertwiner on a tame, unit-symmetric
realization, as Kazhdan and Patterson do on pp. 77–80, and reduces the general statement to that
case. Kazhdan and Patterson fix the additive character (of conductor \(\mathcal O\)) and the
realization of the inducing character; the statement quantifies over all of them, so the
reductions below are additional to their argument.

## The statement at one cover

`kpExceptionalWhittakerDimensionAtCover_of_normalized`: let \(H\) be the Hilbert symbol of order
\(n\) or its inverse, \(|n| = 1\), let the cocycle on the torus be `torusPairing H c`, and let the
cover have a normalized integral splitting \(D_0\). Then `KPExceptionalWhittakerDimensionAtCover`
holds. Fix local splitting data \(D\), a faithful coefficient character, an exceptional datum
\(P\), a lift \(g\) of the longest permutation, a Haar measure \(\mu\), an intertwiner \(I\) with
`HasKPIntertwiningIntegral` for \(\mu\), and a nontrivial additive character \(\psi\).

1. **Realization.** `KPPrincipalSeriesCharacter.exists_isTameUnitSymmetric_of_exceptional`
   (module `KPTameExceptionalRealization`) gives a tame, unit-symmetric datum \(P_0\) with the
   central character of \(P\).
2. **Additive character.** `exists_scale_conductor_zero` gives \(a\) with \(\psi(a\,\cdot)\) of
   conductor \(\mathcal O\), and `rank_kpWhittakerFunctionals_scale` (module
   `KPWhittakerCharacterScaling`) replaces \(\psi\) by \(\psi(a\,\cdot)\).
3. **Nonvanishing and regularity.** \(I \ne 0\) (`HasKPIntertwiningIntegral.ne_zero`), and the
   exceptional central character is regular (`isKPRegular_of_isKPExceptionalCharacter`).
4. **Measure.** A Haar measure on the lifted upper unipotent group is also right invariant
   (`kpWhittaker_isMulRightInvariant`); it is used for the transposes.

For \(r \ge 1\):

5. With an additive Haar measure \(\mu_F\) on \(F\) (points are null,
   `measure_singleton_eq_zero`), the standard intertwiner \(I_0\) at \(P_0\) for the coordinate
   measure `kpInversionMeasure` exists (`exists_hasKPIntertwiningIntegral_coordinate`): the root
   condition at the exceptional character (`kpTameRootCondition_of_exceptional`) gives the power
   root condition (`powerRootCondition_of_norm`). It is nonzero.
6. The Weyl twists of \(P\) and \(P_0\) by \(g\) have equal central characters
   (`centralCharacter_weylTwist`). By
   `rank_kpWhittakerFunctionals_intertwinerImage_eq_of_centralCharacter` (module
   `KPWhittakerImageTransfer`), the Whittaker functionals on the images of \(I\) and \(I_0\) form
   spaces of equal dimension.
7. By `rank_kpWhittakerFunctionals_intertwinerImage`, the latter is the dimension of the range of
   the transpose \(I_0^\sharp\), which is \(N\) by `finrank_range_kpWhittakerTranspose_revPerm`
   (module `KPWhittakerTameExceptionalRank`).

For \(r = 0\) the longest permutation is the identity, so \(g\) lies in the kernel of the
projection and is central. The Weyl twist of \(P\) by \(g\) then has the central character of
\(P_0\), and step 6 compares \(I\) with the identity of the principal series of \(P_0\), which is
nonzero because that principal series is isomorphic to the target of \(I\). The transpose of the
identity is the identity (`kpWhittakerTranspose_eq_of_forall`), so the dimension is that of the
dual of the inducing space of \(P_0\), which is \(N\)
(`finrank_top_dual_torusRepresentation_rankZero`): with no simple transposition, the counting
bounds `finrank_le_kpFreeDotOrbitImageCount` and `kpFreeDotOrbitImageCount_le_finrank` (with torus
evaluations, `kpTameSupportedAt_torusEvaluationDual`) apply to the whole dual.

## The statement

`kpExceptionalWhittakerDimension`: for the covers `steinbergKPCocycle hc ψ n hn hA H c` of the
statement, `kpLocalIntegralSplitting` provides a normalized integral splitting when \(|n| = 1\),
and the statement at one cover applies.
