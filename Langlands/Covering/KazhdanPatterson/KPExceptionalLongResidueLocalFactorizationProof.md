# Proof of the local factorization of the normalized long intertwining operator

The module `KPExceptionalLongResidueLocalFactorizationProof` proves
`KPExceptionalLongResidueLocalFactorizationStatement`
(`kpExceptionalLongResidueLocalFactorizationStatement_holds`). In the setting of
that statement (an exceptional quasicharacter \(\omega\) of
\(\tilde H_{n,\mathbb A}\tilde Z_{\mathbb A}\), its Eisenstein sections
\(\mathcal F_0(\omega)\), a normalized long residue \(\tilde I\), a finite place
\(v\), the local cover at \(v\) with its inclusion \(j_v\), genuine principal
series inducing data \(P\) whose central character matches \(\omega\) through
\(j_v\), and the long intertwining integral \(I\) of a Haar measure), it shows
\[
\mathcal F_0(\omega)\ \le\ \bigvee_{T}\ \operatorname{range}T,
\]
the supremum over the linear maps \(T:V(P)\to\mathcal F_0(\omega)\) that
intertwine \(V(P)\) with right translation through \(j_v\)
(`rightTranslationIntertwiners`) and satisfy \(\tilde I(Tx)=0\) whenever
\(Ix=0\).

## Results

General lemmas:

- `mem_leviPreimage_singletons_iff`: an element of a cover of
  \(\mathrm{GL}_r(L)\) lies in the preimage of the diagonal torus exactly when
  its image is diagonal.
- `exists_sum_rightTranslationIntertwiners_transport`: let
  \(e:W_0\simeq W\) be a linear isomorphism of spaces of functions on a group
  \(X\) commuting with right translation by \(j(g)\), and \(\iota:\rho\simeq\rho'\)
  an equivalence of representations. If \(e f=\sum_y T'_y(x'_y)\) with \(T'_y\)
  intertwining \(\rho'\) with right translation through \(j\) and with values in
  \(W\), then \(f=\sum_y T_y(x_y)\) with
  \(T_y=e^{-1}\circ T'_y\circ\iota\), intertwining \(\rho\) and with values in
  \(W_0\), and \(x_y=\iota^{-1}x'_y\).
- `mem_of_eq_sum_of_forall_mem`, `mem_of_eq_zero`: membership of finite sums and
  of zero in a submodule, stated for equations.

Rank \(0\) and the long intertwining integral:

- `kpBorelHalfModulus_eq_one_of_rank_zero`: for \(\mathrm{GL}_0\), every element
  \(a\) of the covered torus is a coefficient, so \(a^n=1\); the half modulus is a
  positive real number whose \(n\)-th power is \(1\), hence equal to \(1\).
- `HasKPIntertwiningIntegral.ne_zero_of_rank_ne_zero`: for \(r\ne0\) the long
  intertwining integral of a Haar measure is a nonzero operator
  (`HasKPIntertwiningIntegral.ne_zero`, stated for rank \(m+1\)).
- `HasKPIntertwiningIntegral.eq_zero_of_rank_eq_zero`: for \(r=0\) the
  subgroup integrated over is trivial, so the scalar values of \(I f\) are
  \(\mu(\{1\})\) times a translate of \(S_f\); as \(\mu(\{1\})\) is positive and
  finite, \(I\) is injective (`integral_unique`, `scalarValue_injective`).

The local cover at \(v\) (with \(D_0\) the adelic cocycle data
`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`, \(\sigma_v\) the local
cocycle `WeilHilbertSymbol.kpFinitePlaceLocalCocycle`, \(\Phi_v\) the
isomorphism `WeilHilbertSymbol.kpFinitePlaceCoverEquiv` from the local cover of
\(D_0\) at \(v\) onto the extension of \(\sigma_v\), and
\(j_v=\) `WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding` from the extension of
\(\sigma_v\) into the adelic cover; by its definition
(`kpFinitePlaceAdelicEmbedding_apply`) \(j_v\) is the inclusion
\(\iota_v=D_0\)`.localEmbedding (.inl v)` of the \(v\)-factor composed with
\(\Phi_v^{-1}\), that is \(j_v=\iota_v\circ\Phi_v^{-1}\)):

- `kpPowerCenterPreimage_commute_of_hcoeff`: under the coefficient condition
  `hcoeff`, \(\tilde H_{n,\mathbb A}\tilde Z_{\mathbb A}\) commutes with the
  adelic torus preimage (`kpPowerCenterPreimage_central`, with the commutator
  pairing given by the inverse idelic Hilbert pairing,
  `kpIdelicDiagonal_commute_iff`).
- `mem_kpLocalTorusPreimage_iff_kpFinitePlaceCoverEquiv`: \(\Phi_v\) identifies
  the torus preimages.
- `kpFinitePlaceCoverEquiv_mem_kpBorelRadical`: \(\Phi_v\) carries the lifted
  local unipotent group into `kpBorelRadical`. *Proof.* Both
  \(\Phi_v^{-1}\circ\)`kpRadicalSection` and the canonical lift of the upper
  unipotent group are homomorphic sections of the projection over the unipotent
  radical, and such sections are unique (`blockUnipotentSplitting`).
- `kpBorelHalfModulus_eq_borelHalfModulus`: for \(a\) in the covered torus of
  \(\sigma_v\), the local half modulus `kpBorelHalfModulus` at \(a\) equals the
  adelic half modulus `borelHalfModulus` at \(j_v(a)\). Both equal the product
  of \(|t_i|_v\) to the powers of \(\rho\) for \(a\) over \(\mathrm{diag}(t)\)
  (`borelHalfModulus_kpFinitePlaceAdelicEmbedding_of_diagonal`,
  `kpParabolicTriple_inverseHalfModulus_of_diagonal`); for \(r=0\) both are
  \(1\).
- `localEmbedding_kpFinitePlaceCoverEquiv_symm_inl`,
  `starCharacter_localEmbedding_inl`: on coefficients,
  \(j_v=\iota_v\circ\Phi_v^{-1}\) is the identification of roots of unity
  (`kpFinitePlaceCoefficientEquiv`), so a character \(\omega_*\) as in
  `IsKPStarCharacter` restricts there to the faithful coefficient character at
  \(v\) (`kpFinitePlaceCoefficientCharacter`).
- `kpFinitePlaceAdelicEmbedding_center_mem_kpPowerCenterPreimage`: \(j_v\)
  carries the centre of the covered torus at \(v\) into
  \(\tilde H_{n,\mathbb A}\tilde Z_{\mathbb A}\). *Proof.* Transport the central
  element to the level-normalized local Bruhat cover
  (`WeilHilbertSymbol.kpNumberFieldLocalBruhatEquiv`), where it is central in the
  covered torus, and apply `WeilHilbertSymbol.kpNumberFieldLocalCenterToAdelic`.

The two halves of the proof:

- `exists_kpStarRealization`: for \(0\ne f\in\mathcal F_0(\omega)\) there are a
  family \(H\) of local maximal commutative subgroups
  (`exists_isKPLocalMaximalAbelianFamily`) whose restricted product
  \(\tilde H_{*,\mathbb A}\) contains
  \(\tilde H_{n,\mathbb A}\tilde Z_{\mathbb A}\)
  (`kpPowerCenterPreimage_le_kpAdelicLocalProduct`), a character \(\omega_*\)
  as in `IsKPStarCharacter` (`exists_isKPStarCharacter`, applied to the
  extension \(\omega_0\) of `kpAdelicStoneVonNeumann`), and a linear isomorphism
  \(e:\mathcal F_0(\omega)\simeq\mathcal F_*(\omega_*)\) onto
  `borelInducedFunctions` commuting with right translations. The isomorphism and
  its equivariance are clauses of `kpFactorizableSectionsStatement_holds`,
  applied to the invariant probability measure on the quotient given by
  `kpAdelicStoneVonNeumann`.
- `exists_sum_kpEisensteinSections`: every \(0\ne f\in\mathcal F_0(\omega)\) is a
  finite sum \(\sum_y T_y(x_y)\) with \(T_y\) intertwining \(V(P)\) with right
  translation through \(j_v\) and with values in \(\mathcal F_0(\omega)\).
  *Proof.* Take \(H,\omega_*,e\) from `exists_kpStarRealization` and the inducing
  data \(P'\) of `starPrincipalSeriesCharacter` at \(v\) (the subgroup of the
  covered torus carried into \(H_v\) by \(\Phi_v^{-1}\), with character
  \(\omega_*\circ j_v\), where \(j_v=\iota_v\circ\Phi_v^{-1}\)). Its central character equals that of
  \(P\), because both equal \(\omega\circ j_v\) on the centre (the hypothesis on
  \(P\), the previous item on the centre, and \(\omega_*\) extending \(\omega\)),
  so \(V(P)\simeq V(P')\)
  (`KPPrincipalSeriesCharacter.nonempty_principalSeries_iso`,
  `SmoothRep.equivOfIso`). The function \(e f\) is a finite sum of values of
  intertwining maps from \(V(P')\) into \(\mathcal F_*(\omega_*)\)
  (`RestrictedProductCocycleData.exists_sum_rightTranslationIntertwiners`, whose
  hypotheses are the facts on the local cover listed above, the continuity of
  \(\Phi_v\) and \(\Phi_v^{-1}\) from the homeomorphism hypothesis, and
  `kpFinitePlaceCoverEquiv_symm_mem_kpLocalLiftedUnipotent`). Transport through
  \(e\) and the isomorphism of principal series
  (`exists_sum_rightTranslationIntertwiners_transport`, with
  `rightTranslation_mem_kpEisensteinSections`).
- `kpEisensteinSections_le_iSup_range`: hence, for every set \(S\) containing
  these intertwining maps, \(\mathcal F_0(\omega)\) lies in the span of the
  ranges of the maps in \(S\) (zero lies in every submodule).
- `kpLongResidue_eq_zero_of_hasKPIntertwiningIntegral`: every such \(T\)
  satisfies the kernel condition. For \(r\ne0\) the integral \(I\) is nonzero and
  `kpLongResidue_eq_zero_of_kpIntertwiningIntegral_eq_zero` (module
  `KPExceptionalLongResidueIntertwinerKernel`) applies. For \(r=0\), \(Ix=0\)
  forces \(x=0\), and \(\tilde I(0)=0\) by the linearity
  `kpLongResidue_add_smul`.

## Proof of the statement

`kpExceptionalLongResidueLocalFactorizationStatement_holds` applies
`kpEisensteinSections_le_iSup_range` to the set \(S\) of the statement:
every intertwining map \(T\) with values in \(\mathcal F_0(\omega)\) lies in
\(S\) by `kpLongResidue_eq_zero_of_hasKPIntertwiningIntegral`. The chamber
hypothesis of the statement is specialized to the flat families
`flatBorelFamily`, the form used by the lemma, and the meromorphy of the
completed L-functions is read off from the hypothesis on them.

The hypotheses of the statement and the corresponding arguments of the lemmas
agree up to unfolding of reducible definitions and instances, but unifying them
at default transparency unfolds the local cocycle at \(v\) and is very
expensive. The final application is therefore elaborated with
`with_reducible`, and the measure is introduced by `fun` so that its type keeps
the intertwining subgroup that the statement binds with `let`. The proof is
elaborated with `maxRecDepth 2000`.

## Sources and provenance

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
  (1984), 35–142, DOI 10.1007/BF02698770, registered as
  `kazhdan-patterson-1984-metaplectic-forms`. §II.1 has the two realizations of
  \(\mathcal F_0(\omega)\), through \(\tilde H_{n,\mathbb A}\tilde Z_{\mathbb A}\)
  and through \(\tilde H_{*,\mathbb A}\) and \(\omega_*\) (pp. 107–109), the long
  intertwining integral and its factorization (Proposition II.1.2, p. 110), and
  the normalized operator \(\tilde I_{w_0}\) on pure tensors (p. 114). The
  splitting of Proposition I.2.1 (p. 61) and Lemma I.2.7 (p. 71) enter through
  `KPExceptionalLongResidueIntertwinerKernel`.
- The proof is derived. Kazhdan and Patterson obtain the factorization from the
  tensor product formula on pure tensors in the realization through
  \(\tilde H_{*,\mathbb A}\). Here the spanning by local intertwining maps comes
  from that realization (`kpFactorizableSectionsStatement_holds`) and the
  expansion at one place of `KPPlaceSplitIntertwiners`. The kernel condition for
  each map comes from `KPExceptionalLongResidueIntertwinerKernel`, which does not
  use the tensor product formula. The data \(H\) and \(\omega_*\) come from
  `KPStarCharacterExistence`.
