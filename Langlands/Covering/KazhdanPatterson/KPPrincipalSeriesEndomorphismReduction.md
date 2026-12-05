# Endomorphisms of genuine principal series from Weyl-translate isomorphisms

The module `Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesEndomorphismReduction` proves
`kpPrincipalSeriesEndomorphism_of_weylTranslate`. The hypothesis is the proposition
`KPPrincipalSeriesWeylTranslateStatement`, and the conclusion is
`KPPrincipalSeriesEndomorphismStatement`, both at universe `u`.

## Setting

The setting is that of the two statements in
`KPPrincipalSeriesIrreducibilityInputStatements`:

- \(F\) is a nonarchimedean local field with a primitive \(n\)-th root of unity and
  \(n\ne0\) in \(F\);
- \(H\) is the Hilbert pairing or its inverse, and \(\sigma\) is the parameter-\(c\)
  Kazhdan–Patterson cocycle `steinbergKPCocycle` on \(\mathrm{GL}_r(F)\), \(r>0\);
- \(D\) is an open local splitting and \(\varepsilon\) a faithful character of \(\mu_n(F)\);
- \(\Omega\) is a maximal abelian subgroup of the covered torus \(\widetilde T\), and
  \(\omega'\) is a continuous genuine character of \(\Omega\) with restriction \(\omega\) to the
  centre \(Z(\widetilde T)\).

Assume every positive-root character `kpRootPowerCharacter` of \(\omega\) differs from the
normalized absolute value and from its inverse. The conclusion is that the genuine principal
series `kpGenuinePrincipalSeries` of \(\omega'\) has a one-dimensional space of endomorphisms.

## Proof of the main theorem

1. **Standard position.** Let \(\mu_i\) be the coordinate characters of \(\omega\)
   (`kpCoordinatePowerCharacter`). By `exists_perm_isIntervalValued` there is a permutation
   \(w_0\) with \(\mu\circ w_0\) interval-valued. Let \(g\) be the lift `kpPermutationLift` of
   \(w_0^{-1}\) and \(\omega_2\) = `kpWeylTwist σ hg ω`. By
   `kpCoordinatePowerCharacter_kpWeylTwist`, the coordinate characters of \(\omega_2\) are
   \(\mu_2=\mu\circ w_0\).
2. **Extension.** \(\omega_2\) is continuous (`continuous_kpWeylTwist`). By
   `exists_continuous_extension_of_center` it extends to a continuous character \(\theta\) of
   \(\Omega\). The centre \(Z(\widetilde T)\) is closed, as the centralizer of everything, and of
   finite index (`finite_quotient_center_leviPreimage_singletons`), hence open. An extension
   exists because \(\mathbb C^\times\) is divisible (`CommutatorTwistModel.exists_extend_character`),
   and it is continuous because it is continuous on an open subgroup. Conjugation by \(g\) fixes
   the central coefficients, so \(\theta\) is genuine.
3. **Weyl translate.** The hypothesis, applied to \(\omega'\), \(\theta\), \(w_0^{-1}\) and
   \(g\), gives an isomorphism between the two principal series. Their endomorphism spaces
   therefore have the same rank (`Linear.homCongr`).
4. **The translate.** Let \(L\) = `equalValueRoots μ₂` and
   \(\chi_2(d)=\omega_2(s(\operatorname{diag}(d)^n))\). Since \(\mu_2\) is interval-valued, the
   blocks of \(L\) are its level sets (`kpBlock_equalValueRoots_eq_iff`). Hence \(v\in W_L\)
   exactly when \(\mu_2\circ v=\mu_2\).
   - \(\chi_2\) is \(W_L\)-invariant (`kpTorusPowerSection_comp_permute_eq`).
   - \(\chi_2\) is trivial on the coroots of \(L\), because the root character is
     \(\mu_2(t)/\mu_2(t+1)\) (`kpRootPowerCharacter_apply_eq_div`).
   - Every \(v\) with \(\chi_2(d\circ v)=\chi_2(d)\) for all \(d\) lies in \(W_L\): test on
     \(d=e_k(a)\) (`Pi.mulSingle_comp_equiv`).
   - For \(v\in W_L\), the Weyl twist by \(v\) fixes \(\omega_2\) (`kpWeylTwist_eq_self_iff`,
     using the Hilbert-symbol laws `kpHilbertSymbol_laws`).
5. **Stone–von Neumann.** Let \(\tau\) = `genuineTorusInduction` of \(\theta\).
   `genuineTorusInduction_properties` shows four facts, by the Library's
   `HeisenbergSmoothInduction`:
   - \(\tau\) is irreducible and finite-dimensional;
   - the centre acts through \(\theta\);
   - its endomorphisms have rank one.

   `genuineTorusInduction_conj_iso`: if the Weyl twist by \(v\) fixes the central character,
   then the conjugate of \(\tau\) by a lift of \(v\) is irreducible with the same central
   character. So it admits a nonzero intertwiner to \(\tau\), which is an isomorphism by Schur's
   lemma.
6. **Conclusion.** `rank_kpNormalizedInduction_eq_one`, applied to the shape
   `kpRootShape r ∅` \(=\) `BlockShape.singletons r` (`kpRootShape_empty`), gives rank one.

## Supporting theorems

- `kpLeviInduction_univ_rank_eq_one`: let \(\tau\) be a nonzero finite-dimensional genuine
  smooth representation of the covered torus whose endomorphism space has rank at most one.
  Suppose the power sections act
  through a character \(\chi\) whose stabilizer is \(W_L\), which is trivial on the coroots of
  \(L\), and that the \(W_L\)-conjugates of \(\tau\) are isomorphic to \(\tau\). Then
  \(i^G_\varnothing\tau\) has one-dimensional endomorphisms, where \(G\) is the covered
  standard Levi of all simple roots.
  - The upper bound combines `kpLeviReduction_rank_le_one` (module
    `KPLeviReductionEndomorphism`) with `kpBlockCase_rank_le_one` (module
    `KPBlockCaseEndomorphism`).
  - The lower bound uses that \(\tau\) is nonzero: then the induced representation is
    nonzero (`Aubert.General.nontrivial_normalizedInduction`), so its identity is a nonzero
    endomorphism.
- `rank_kpNormalizedInduction_eq_one`: the same conclusion, under the same hypotheses
  (in particular \(\tau\) nonzero), for the genuine normalized induction
  `kpNormalizedInduction` along any block shape \(B\) equal to `kpRootShape r ∅`. After
  substituting \(B\), `kpAmbientInductionIso` identifies the pullback of the genuine
  induction to the covered Levi of all simple roots with `kpLeviInduction`. Intertwiners of
  pullbacks along a surjective homomorphism are the original intertwiners
  (`intertwiningMapCompEquiv`).

## Provenance

The statement is the endomorphism input of the Library's reduction
`kpPrincipalSeriesIrreducibility_of_inputs` of the irreducibility of genuine principal series
under the root condition (Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), Corollary I.2.8, printed p. 71). The present derivation is not taken from that paper.
It computes the commuting algebra by the Bernstein–Zelevinsky support-filtration method, in the
modules `KPLeviReductionEndomorphism` and `KPBlockCaseEndomorphism`. It uses the Weyl-translate
isomorphism only to reach standard position, and the Stone–von Neumann theorem of
`HeisenbergSmoothInduction` for the covered torus.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
