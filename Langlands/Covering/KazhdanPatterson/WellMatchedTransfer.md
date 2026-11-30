# Transfer between well-matched special pairs

This module constructs, on objects, the transfer of representations
between two groups with matching special pairs. It proves the
properties of the transfer that Proposition 3.19 of Kaplan, Lapid and
Zou (see Sources) uses to make it an equivalence of categories
\(M_{\chi_1}(G_1)\to M_{\chi_2}(G_2)\). All representations are complex
representations of groups without topology, on arbitrary complex vector
spaces.

For \(i=1,2\) let \(G_i\) be a group and \(A_i\), \(H_i\), \(N_i\)
subgroups of \(G_i\) forming a special pair
(`h₁ : IsSpecialPair A₁ H₁ N₁`, `h₂ : IsSpecialPair A₂ H₂ N₂`, module
`Langlands.Covering.KazhdanPatterson.SpecialPair`; \(G_i\) plays the
role of the source's \(A\)-covering and \(A_i\) of its kernel). Let
\(L_i\) be a subgroup of \(G_i\) with \(L_i\le N_i\) (`hL₁`, `hL₂`)
that is Lagrangian in \(N_i\)
(`hLag₁ : IsLagrangian (L₁.subgroupOf N₁)`, `hLag₂`: its centralizer
in \(N_i\) is \(L_i\)), and let \(\theta_i\colon L_i\to\mathbb C^\times\)
be a character. Let \(\iota\colon H_1\to H_2\) be a group isomorphism
(`ι : H₁ ≃* H₂`) such that

- `hιN`: for \(x\in H_1\), \(x\in N_1\) if and only if
  \(\iota(x)\in N_2\);
- `hθι`: \(\theta_2(\iota(x))=\theta_1(x)\) for every \(x\in H_1\) with
  \(x\in L_1\) and \(\iota(x)\in L_2\).

The transfer of a representation \(\pi\) of \(G_1\) is
\[
T\pi=\operatorname{LI}_{\theta_2}\bigl(\operatorname{LR}_{\theta_1}\pi\circ\iota^{-1}\bigr)
\]
(`wellMatchedTransfer`). It is defined for every \(\pi\). Further
hypotheses enter the results below: \(A_i\le L_i\) (`hAL₁`, `hAL₂`),
\(\theta_i\) injective on \(A_i\) (`hθ₁`, `hθ₂`), and \(A_i\) central
(`hAc₁ : A₁ ≤ center G₁`, `hAc₂`), finite and cyclic
(`[IsCyclic A₁] [Finite A₁]`, and the same for \(A_2\)). Under these
hypotheses the module proves:

- \(\operatorname{LR}_{\theta_2}(T\pi)\cong\operatorname{LR}_{\theta_1}\pi\circ\iota^{-1}\)
  (`lagrangianRestrictionWellMatchedTransferEquiv`, using `hAL₂`, `hθ₂`);
- \(T\pi\) is locally-\(\chi_2\) on \(Z_{N_2}(G_2)=N_2\cap Z(G_2)\) for
  the restriction \(\chi_2\) of \(\theta_2\)
  (`isLocallyCharacter_wellMatchedTransfer`, using `hAL₂`, `hθ₂`,
  `hAc₂`, `[IsCyclic A₂]`, `[Finite A₂]`);
- a representation of \(G_2\) that is locally-\(\chi_2\) on
  \(Z_{N_2}(G_2)\) and whose \(\theta_2\)-restriction is isomorphic to
  \(\operatorname{LR}_{\theta_1}\pi\circ\iota^{-1}\) is isomorphic to
  \(T\pi\) (`equivWellMatchedTransfer`, using the same hypotheses);
- the transfer \(T'\) back along \(\iota^{-1}\) satisfies
  \(T'T\pi\cong\pi\) for \(\pi\) locally-\(\chi_1\) on \(Z_{N_1}(G_1)\)
  (`wellMatchedTransferSymmEquiv`) and \(TT'\pi_2\cong\pi_2\) for
  \(\pi_2\) locally-\(\chi_2\) on \(Z_{N_2}(G_2)\)
  (`wellMatchedTransferTransferSymmEquiv`).

The Lagrangian extension \(\tau[\theta]\), the Lagrangian induction
\(\operatorname{LI}_\theta\tau=\operatorname{Ind}_{LH}^G\tau[\theta]\)
and the Lagrangian restriction
\(\operatorname{LR}_\theta\pi=\pi^{(\theta)}|_H\) are
`lagrangianExtension`, `lagrangianInduction` and
`lagrangianRestriction` of the module
`Langlands.Covering.KazhdanPatterson.LagrangianInduction`; induction is
Mathlib's coinduction `Representation.coind`.
`LocallyCharacterCompatible L H θ τ` (module
`Langlands.Covering.KazhdanPatterson.LocallyCharacterExtension`) says
that every vector is killed by a power of all the operators
\(\tau(z)-\theta(z)\), \(z\in L\cap H\), with an exponent common to all
\(z\). `IsLocallyCharacter π (N ⊓ center G).subtype χ` says the same
for \(\pi\) and the elements of \(N\cap Z(G)\). The sections below list,
for each result, which of the hypotheses it uses.

## Matching conditions

- `mem_iff_of_map_eq`: let \(p_1\colon G_1\to\bar G\) and
  \(p_2\colon G_2\to\bar G\) be homomorphisms to a common group, with
  \(\ker p_i\le N_i\) and \(p_1(N_1)=p_2(N_2)\), and let \(\iota\) lie
  over \(\bar G\): \(p_2(\iota(x))=p_1(x)\) for \(x\in H_1\). Then
  \(x\in N_1\) if and only if \(\iota(x)\in N_2\), for \(x\in H_1\); this
  is the hypothesis `hιN`. If \(y\in N_2\) has \(p_2(y)=p_1(x)\), then
  \(\iota(x)y^{-1}\in\ker p_2\le N_2\), and symmetrically. For coverings
  whose kernels are \(A_1\) and \(A_2\), \(\ker p_i\le N_i\) is the
  inclusion \(A_i\le N_i\) of a special pair (`IsSpecialPair.le_right`).
- `congruous_iff` (`h₁`, `h₂`, `hL₁`, `hLag₁`, `hLag₂`, `hιN`): the
  hypothesis `hθι` holds exactly when
  \(\theta_2(\iota(x))=\theta_1(x)\) for all \(x\in H_1\cap N_1\). Indeed
  \(H_i\cap N_i\le L_i\) (`IsSpecialPair.inf_le_of_isLagrangian`, module
  `Langlands.Covering.KazhdanPatterson.LagrangianInduction`) and
  \(L_1\le N_1\), so the elements \(x\in H_1\) with \(x\in L_1\) and
  \(\iota(x)\in L_2\) are those of \(H_1\cap N_1\). Thus `hθι` says that
  the restrictions of \(\theta_1\) and \(\theta_2\) to \(H_1\cap N_1\)
  and \(H_2\cap N_2\) correspond under \(\iota\).

## The transfer

- `locallyCharacterCompatible_comp_symm` (`h₁`, `hLag₁`, `hL₂`, `hιN`,
  `hθι`): if a representation \(\tau\) of \(H_1\) is locally-\(\theta_1\)
  on \(L_1\cap H_1\), then \(\tau\circ\iota^{-1}\) is locally-\(\theta_2\)
  on \(L_2\cap H_2\). For \(z\in L_2\cap H_2\), \(\iota^{-1}(z)\) lies in
  \(N_1\) by `hιN` and hence in \(L_1\), and
  \(\theta_1(\iota^{-1}(z))=\theta_2(z)\) by `hθι`.
- `transferRestriction` (`h₁`, `hL₁`, `hLag₁`): the representation
  \(\operatorname{LR}_{\theta_1}\pi\circ\iota^{-1}\) of \(H_2\), on the
  \(\theta_1\)-part of \(\pi\). By
  `locallyCharacterCompatible_transferRestriction` (with `hL₂`, `hιN`,
  `hθι`), it is locally-\(\theta_2\) on \(L_2\cap H_2\), because
  \(\operatorname{LR}_{\theta_1}\pi\) is locally-\(\theta_1\) on
  \(L_1\cap H_1\) (`locallyCharacterCompatible_lagrangianRestriction`).
- `wellMatchedTransfer` (`h₁`, `h₂`, `hL₁`, `hLag₁`, `hL₂`, `hLag₂`,
  `hιN`, `hθι`): the representation
  \(T\pi=\operatorname{LI}_{\theta_2}(\operatorname{LR}_{\theta_1}\pi\circ\iota^{-1})\)
  of \(G_2\).
- `lagrangianRestrictionWellMatchedTransferEquiv` (also `hAL₂`, `hθ₂`):
  \(\operatorname{LR}_{\theta_2}(T\pi)\cong\operatorname{LR}_{\theta_1}\pi\circ\iota^{-1}\).
  This is `lagrangianRestrictionInductionEquiv` (Proposition 3.10 (1),
  \(\operatorname{LR}\circ\operatorname{LI}\cong\mathrm{id}\)) for the
  second pair.
- `isLocallyCharacter_wellMatchedTransfer` (also `hAc₂`,
  `[IsCyclic A₂]`, `[Finite A₂]`): \(T\pi\) is locally-\(\chi_2\) on
  \(N_2\cap Z(G_2)\), by `isLocallyCharacter_lagrangianInduction`.
- `equivWellMatchedTransfer` (the same hypotheses): if \(\pi_2\) is a
  representation of \(G_2\) that is locally-\(\chi_2\) on
  \(N_2\cap Z(G_2)\) (`hπ₂`) and
  \(e\colon\operatorname{LR}_{\theta_2}\pi_2\cong\operatorname{LR}_{\theta_1}\pi\circ\iota^{-1}\),
  then \(\pi_2\cong T\pi\). By `lagrangianInductionRestrictionEquiv`
  (Proposition 3.10 (1), \(\operatorname{LI}\circ\operatorname{LR}\cong\mathrm{id}\)
  on locally-\(\chi_2\) representations),
  \(\pi_2\cong\operatorname{LI}_{\theta_2}\operatorname{LR}_{\theta_2}\pi_2\).
  Then `lagrangianInductionEquivOfEquiv` (module
  `Langlands.Covering.KazhdanPatterson.LagrangianCharacterIndependence`)
  applied to \(e\) gives
  \(\operatorname{LI}_{\theta_2}\operatorname{LR}_{\theta_2}\pi_2\cong T\pi\).

## The inverse transfer

The data \((h_2,h_1,L_2,\theta_2,L_1,\theta_1,\iota^{-1})\) satisfy the
same hypotheses as \((h_1,h_2,L_1,\theta_1,L_2,\theta_2,\iota)\):

- `symm_mem_iff` (`hιN`): for \(y\in H_2\), \(y\in N_2\) if and only if
  \(\iota^{-1}(y)\in N_1\);
- `symm_character_eq` (`hθι`): \(\theta_1(\iota^{-1}(y))=\theta_2(y)\)
  for every \(y\in H_2\) with \(y\in L_2\) and \(\iota^{-1}(y)\in L_1\).

The transfer back along \(\iota^{-1}\) is `wellMatchedTransfer` applied
to these data.

- `wellMatchedTransferSymmEquiv` (`h₁`, `h₂`, `hL₁`, `hLag₁`, `hL₂`,
  `hLag₂`, `hιN`, `hθι`, `hAL₁`, `hθ₁`, `hAc₁`, `[IsCyclic A₁]`,
  `[Finite A₁]`, `hAL₂`, `hθ₂`): for a representation \(\pi\) of
  \(G_1\) that is locally-\(\chi_1\) on \(N_1\cap Z(G_1)\) (`hπ`), the
  transfer of \(T\pi\) back along \(\iota^{-1}\) is isomorphic to
  \(\pi\). Composing the isomorphism
  \(\operatorname{LR}_{\theta_2}(T\pi)\cong\operatorname{LR}_{\theta_1}\pi\circ\iota^{-1}\)
  with \(\iota\) (`equivCompOfEq`, module
  `Langlands.Covering.KazhdanPatterson.LagrangianInduction`) gives
  \(\operatorname{LR}_{\theta_2}(T\pi)\circ\iota\cong\operatorname{LR}_{\theta_1}\pi\).
  Inducing gives an isomorphism from the transfer back to
  \(\operatorname{LI}_{\theta_1}\operatorname{LR}_{\theta_1}\pi\)
  (`lagrangianInductionEquivOfEquiv`), and that is isomorphic to \(\pi\)
  by `lagrangianInductionRestrictionEquiv`.
- `wellMatchedTransferTransferSymmEquiv` (`hAL₂`, `hθ₂`, `hAc₂`,
  `[IsCyclic A₂]`, `[Finite A₂]`, `hAL₁`, `hθ₁` and the data): for a
  representation \(\pi_2\) of \(G_2\) that is locally-\(\chi_2\) on
  \(N_2\cap Z(G_2)\) (`hπ₂`), transferring \(\pi_2\) to \(G_1\) along
  \(\iota^{-1}\) and back along \(\iota\) gives a representation
  isomorphic to \(\pi_2\). It is `wellMatchedTransferSymmEquiv` for the
  data with the indices exchanged and \(\iota^{-1}\) in place of
  \(\iota\).

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Representation Theory 27 (2023),
1041–1087, [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659).
The source writes \(G_i\) for the \(A\)-coverings and
\(\underline G\) for their common base; this page writes \(\bar G\) for
the base.

- §3.6, Definition 3.17, printed p. 1058 (PDF p. 18): "Let
  \(p_i\colon G_i\to\underline G\), where \(i=1,2\) be two
  \(A\)-coverings of \(\underline G\). We say that \(G_1\) and \(G_2\)
  are well matched if \(G_i\) admits a special pair \((H_i,N_i)\) for
  \(i=1,2\), such that the following conditions hold. (1)
  \(p_1(H_1)=p_2(H_2)\), \(p_1(N_1)=p_2(N_2)\) and
  \(p_1(Z_{H_1\cap N_1}(G))=p_2(Z_{H_2\cap N_2}(G))\). (2) \(H_1\) and
  \(H_2\) are isomorphic as covering groups." An isomorphism
  \(\iota_{H_1}^{H_2}\colon H_1\to H_2\) of covering groups (3.18)
  induces the equivalence \(I_{H_1}^{H_2}\colon M(H_1)\to M(H_2)\)
  (3.19).
- Definition 3.18, printed p. 1058: for a subgroup \(\underline B\) of
  \(\underline H\) and \(B_i=p_i^{-1}(\underline B)\), "characters
  \(\theta_i\) of \(B_i\) are congruous if
  \(\theta_1=\theta_2\circ\iota_{H_1}^{H_2}\)"; genuine characters
  \(\chi_i\) of \(Z_{N_i}(G_i)\) are compatible if their restrictions to
  \(Z_{H_i\cap N_i}(G_i)\) are congruous.
- Proposition 3.19, printed pp. 1058–1059 (PDF pp. 18–19): for
  well-matched special pairs and compatible genuine characters
  \(\chi_i\) of \(Z_{N_i}(G_i)\), there is an equivalence of categories
  \(\mathfrak F^{G_2,H_2,\chi_2}_{G_1,H_1,\chi_1}\colon M_{\chi_1}(G_1)\to M_{\chi_2}(G_2)\).
  It is compatible with contragredients and with twists by characters
  of \(\underline G\). For \(\Gamma=\underline G/\underline H\) abelian
  and \(\varphi_i\) congruous characters of
  \(Z_{H_i\cap N_i}(G)\), it gives a bijection between the sets of
  \(\operatorname{PD}(\Gamma)\)-orbits under twisting in
  \(\operatorname{Irr}_{\varphi_i}(G_i)\), where
  \(\operatorname{PD}(\Gamma)\) is the Pontryagin dual of \(\Gamma\).
- Proof of Proposition 3.19, printed p. 1059 (PDF p. 19): "Let \(X\) be
  the set of pairs \((\psi_1,\psi_2)\) of congruous characters of
  \(H_i\cap N_i\) such that \(\psi_i\) and \(\chi_i\) are consistent for
  \(i=1,2\). … Fixing \((\psi_1,\psi_2)\in X\) we define (3.20)
  \(\mathfrak F^{G_2,H_2,\chi_2}_{G_1,H_1,\chi_1}=\operatorname{LI}^{G_2,\chi_2}_{H_2,\psi_2}\circ
  I^{H_2,\psi_2}_{H_1,\psi_1}\circ\operatorname{LR}^{G_1,\chi_1}_{H_1,\psi_1}\)",
  where \(I^{H_2,\psi_2}_{H_1,\psi_1}\) is the restriction of
  \(I_{H_1}^{H_2}\) to \(M_{\psi_1}(H_1)\). The proof then draws the
  commutative square
  \(\operatorname{LR}_{H_2,\psi_2}^{G_2,\chi_2}\circ\mathfrak F\cong
  I^{H_2,\psi_2}_{H_1,\psi_1}\circ\operatorname{LR}_{H_1,\psi_1}^{G_1,\chi_1}\)
  of equivalences of categories.

Correspondence and differences:

- The source's \(\operatorname{LI}^{G,\chi}_{H,\psi}\) and
  \(\operatorname{LR}^{G,\chi}_{H,\psi}\) (Proposition 3.10) are defined
  by choosing a Lagrangian subgroup \(L\) of \(N\) and a character
  \(\theta\) of \(L\) extending \(\chi\psi\) on
  \(Z(N)=Z_N(G)(N\cap H)\). Here \(L_i\) and \(\theta_i\) are given
  directly. The source's \(\chi_i\) and \(\psi_i\) are the restrictions
  of \(\theta_i\) to \(N_i\cap Z(G_i)\) and to \(H_i\cap N_i\). These
  restrictions are automatically consistent, and the
  congruity of \(\psi_1\) and \(\psi_2\) is the hypothesis `hθι`
  (`congruous_iff`). The existence of such \(\theta_i\) for given
  compatible \(\chi_i\) (that the source's set \(X\) is non-empty, and
  the extension of \(\chi_i\psi_i\) to \(L_i\)) is not formalized here.
- The source's functor \(I_{H_1}^{H_2}\) is composition with
  \(\iota^{-1}\) (`transferRestriction`). The source's isomorphism of
  covering groups lies over \(\underline H\). Here only `hιN`
  (\(\iota(H_1\cap N_1)=H_2\cap N_2\)) is assumed, and
  `mem_iff_of_map_eq` derives it from condition (1) of Definition 3.17
  for \(N_i\) and from \(\iota\) lying over the base. The condition on
  \(p_i(Z_{H_i\cap N_i}(G_i))\) is not used.
- Genuineness of \(\chi_i\) is replaced by its algebraic consequence,
  injectivity of \(\theta_i\) on \(A_i\). The inclusions
  \(A_i\le L_i\), which hold in the source since
  \(A_i\le Z(N_i)\le L_i\), are assumed.
- The source's \(M_\chi(G)\) consists of the locally-\(\chi\)
  representations. The transfer is constructed for every
  representation, and the results above are the source's statements on
  objects, for each representation separately. The functoriality and
  naturality of the transfer and its isomorphisms are not formalized,
  so neither is the equivalence of categories itself.
- The independence of the transfer of the choice of
  \((\psi_1,\psi_2)\in X\), and of \(L_i\) and \(\theta_i\), is not
  formalized here. Neither are the compatibility with contragredients
  and twists, nor the bijection of \(\operatorname{PD}(\Gamma)\)-orbits.
- The groups carry no topology and the representations no smoothness
  condition. Induction is coinduction; \(L_iH_i\) has finite index in
  \(G_i\).
