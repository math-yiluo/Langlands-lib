# Independence of the well-matched transfer from the special pair

This module formalizes Lemma 3.20 of Kaplan, Lapid and Zou (see
Sources) on objects. Well-matched special pairs \((H_i,N_i)\) and
\((H_i',N_i')\) with \(H_i\le H_i'\) and \(N_i'\le N_i\) give
isomorphic transfers of a representation of \(G_1\) to \(G_2\). The
statement is an equivalence of representations for one choice of
Lagrangian subgroups and characters. All groups are abstract groups
without topology, and representations are complex representations on
arbitrary vector spaces.

For \(i=1,2\) let \(G_i\) be a group and \(A_i\), \(H_i\), \(N_i\),
\(H_i'\), \(N_i'\) subgroups of \(G_i\) such that \((H_i,N_i)\) and
\((H_i',N_i')\) are special pairs with kernel \(A_i\)
(`h₁ : IsSpecialPair A₁ H₁ N₁`, `h₁' : IsSpecialPair A₁ H₁' N₁'`, `h₂`,
`h₂'`), with \(H_i\le H_i'\) (`hH₁`, `hH₂`) and \(N_i'\le N_i\) (`hN₁`,
`hN₂`). Let \(P_i\) be a Lagrangian subgroup of \(N_i\cap H_i'\)
(`hP₁ : P₁ ≤ N₁ ⊓ H₁'`, `hLagP₁ : IsLagrangian (P₁.subgroupOf (N₁ ⊓ H₁'))`,
and `hP₂`, `hLagP₂`), let \(L_i\) be a Lagrangian subgroup of \(N_i'\)
(`hL₁ : L₁ ≤ N₁'`, `hLag₁ : IsLagrangian (L₁.subgroupOf N₁')`, and
`hL₂`, `hLag₂`), and let \(\theta_i\) be a character of \(P_iL_i\)
(`θ₁ : (P₁ ⊔ L₁ : Subgroup G₁) →* ℂˣ`, `θ₂`). Write \(\theta_i'\) for the
restriction of \(\theta_i\) to \(L_i\)
(`θ₁.comp (Subgroup.inclusion le_sup_right)`). Let
\(\iota'\colon H_1'\to H_2'\) and \(\iota\colon H_1\to H_2\) be group
isomorphisms (`ι' : H₁' ≃* H₂'`, `ι : H₁ ≃* H₂`) such that

- `hιι'`: \(\iota\) is the restriction of \(\iota'\):
  \(\iota(x)=\iota'(x)\) for \(x\in H_1\);
- `hιP`: for \(x\in H_1'\), \(x\in P_1\) if and only if
  \(\iota'(x)\in P_2\);
- `hθιP`: \(\theta_2(\iota'(x))=\theta_1(x)\) for every \(x\in H_1'\)
  with \(x\in P_1\) and \(\iota'(x)\in P_2\);
- `hι'N`: for \(x\in H_1'\), \(x\in N_1'\) if and only if
  \(\iota'(x)\in N_2'\);
- `hιN`: for \(x\in H_1\), \(x\in N_1\) if and only if
  \(\iota(x)\in N_2\).

The main result also assumes \(A_1\le L_1\) (`hAL₁`), that
\(\theta_1'\) is injective on \(A_1\)
(`hθ₁ : Function.Injective ((θ₁.comp (Subgroup.inclusion le_sup_right)).comp (Subgroup.inclusion hAL₁))`),
and that \(A_1\) is central, finite and cyclic
(`hAc₁ : A₁ ≤ center G₁`, `[IsCyclic A₁]`, `[Finite A₁]`). No
condition on \(A_2\) beyond the special pair conditions is used.

`IsSpecialPair A H N` (module
`Langlands.Covering.KazhdanPatterson.SpecialPair`) says: \(A\le H\),
\(H\) is normal of finite index in \(G\), \(A\le N\), every commutator
\([g,n]\) with \(g\in G\), \(n\in N\) lies in \(A\), \(N\) centralizes
\(H\), and \(Z_G(H\cap N)=NH\). `IsLagrangian L` for a subgroup \(L\)
of a group \(N\) (module
`Langlands.Covering.KazhdanPatterson.HeisenbergLagrangian`) is
\(Z_N(L)=L\). Products of subgroups are written as joins `⊔`. A
representation is locally-\(\chi\) on a subgroup \(Z\) if every vector
is killed by a power of all the operators \(\pi(z)-\chi(z)\),
\(z\in Z\), with an exponent common to all \(z\) (`IsLocallyCharacter`;
`LocallyCharacterCompatible Z H χ ρ` for a representation \(\rho\) of
\(H\) is the same condition on \(Z\cap H\); module
`Langlands.Covering.KazhdanPatterson.LocallyCharacterExtension`).

For a special pair \((H,N)\), a Lagrangian subgroup \(L\) of \(N\) and a
character \(\theta\) of \(L\), the module
`Langlands.Covering.KazhdanPatterson.LagrangianInduction` defines the
Lagrangian extension \(\tau[\theta]\) of a representation \(\tau\) of
\(H\) to \(LH\), the Lagrangian induction
\(\operatorname{LI}_\theta\tau=\operatorname{Ind}_{LH}^G\tau[\theta]\)
(`lagrangianInduction`) and the Lagrangian restriction
\(\operatorname{LR}_\theta\pi\) (`lagrangianRestriction`), with
\(\operatorname{Ind}\) realized as coinduction. The module
`Langlands.Covering.KazhdanPatterson.WellMatchedTransfer` defines the
transfer
\(T\pi=\operatorname{LI}_{\theta_2}(\operatorname{LR}_{\theta_1}\pi\circ\iota^{-1})\)
of a representation \(\pi\) of \(G_1\) (`wellMatchedTransfer`), for
special pairs, Lagrangian subgroups, characters and an isomorphism
satisfying its matching and congruence hypotheses.

The results are:

- `congruous_sup` (`h₁`, `hH₁`, `hN₁`, `hP₁`, `hLagP₁`, `hL₁`, `hιι'`,
  `hιP`, `hθιP`): \(\theta_2(\iota(x))=\theta_1(x)\) for \(x\in H_1\)
  with \(x\in P_1L_1\) and \(\iota(x)\in P_2L_2\); this is the
  congruence hypothesis of the transfer through \((H_i,N_i)\) with the
  Lagrangian subgroups \(P_iL_i\) of \(N_i\)
  (`IsSpecialPair.isLagrangian_sup`) and the characters \(\theta_i\).
- `congruous_sup_right` (`h₁'`, `hN₁`, `hL₁`, `hLagP₁`, `hιP`, `hθιP`):
  \(\theta_2'(\iota'(x))=\theta_1'(x)\) for \(x\in H_1'\) with
  \(x\in L_1\) and \(\iota'(x)\in L_2\); this is the congruence
  hypothesis of the transfer through \((H_i',N_i')\) with \(L_i\) and
  \(\theta_i'\).
- `wellMatchedTransferPairEquiv` (all hypotheses above): for every
  representation \(\pi\) of \(G_1\) that is locally-\(\chi_1\) on
  \(Z_{N_1}(G_1)=N_1\cap Z(G_1)\), where \(\chi_1\) is the restriction
  of \(\theta_1\) (`hπ`; \(N_1\cap Z(G_1)\le P_1L_1\) by the Library's
  `inf_center_le_of_isLagrangian`), an equivalence of representations
  of \(G_2\)
  \[
  T'\pi=\operatorname{LI}^{(H_2',N_2')}_{\theta_2'}
  \bigl(\operatorname{LR}^{(H_1',N_1')}_{\theta_1'}\pi\circ\iota'^{-1}\bigr)
  \;\simeq\;
  \operatorname{LI}^{(H_2,N_2)}_{\theta_2}
  \bigl(\operatorname{LR}^{(H_1,N_1)}_{\theta_1}\pi\circ\iota^{-1}\bigr)=T\pi ,
  \]
  stated as `(wellMatchedTransfer h₁' h₂' hL₁ hLag₁ θ₁' hL₂ hLag₂ θ₂' ι' hι'N … π).Equiv
  (wellMatchedTransfer h₁ h₂ … θ₁ … θ₂ ι hιN … π)`, with \(\theta_i'\)
  written `θᵢ.comp (Subgroup.inclusion le_sup_right)` and the
  congruence arguments supplied by `congruous_sup_right` and
  `congruous_sup`.

The intermediate declarations are described in the sections below.

## Results used

From `Langlands.Covering.KazhdanPatterson.SpecialPair`: the field
`IsSpecialPair.le_centralizer` (\(N\) centralizes \(H\)). From
`Langlands.Covering.KazhdanPatterson.LagrangianInduction`:
`mem_of_mem_center_of_isLagrangian` (an element of \(N\) that commutes
with all of \(N\) lies in every Lagrangian subgroup of \(N\)),
`inf_center_le_of_isLagrangian`, `equivCompOfEq`,
`lagrangianRestriction`, `locallyCharacterCompatible_lagrangianRestriction`,
`lagrangianInduction`, `lagrangianRestrictionInductionEquiv`
(\(\operatorname{LR}_\theta\operatorname{LI}_\theta\tau\cong\tau\) when
\(A\le L\) and \(\theta\) is injective on \(A\)) and
`lagrangianInductionRestrictionEquiv`
(\(\pi\cong\operatorname{LI}_\theta\operatorname{LR}_\theta\pi\) when
moreover \(A\) is central, finite and cyclic and \(\pi\) is
locally-\(\chi\) on \(Z_N(G)\)). From
`Langlands.Covering.KazhdanPatterson.LocallyCharacterExtension`:
`locallyCharacterExtension`, `locallyCharacterExtension_inclusion_right`,
`isLocallyCharacter_locallyCharacterExtension` and the uniqueness
theorem `eq_locallyCharacterExtension`. From
`Langlands.Covering.KazhdanPatterson.LagrangianCharacterIndependence`:
`lagrangianInductionEquivOfEquiv` (Lagrangian inductions of isomorphic
representations are isomorphic). From
`Langlands.Covering.KazhdanPatterson.WellMatchedTransferProperties`:
`lagrangianRestrictionEquivOfEquiv`. From
`Langlands.Covering.KazhdanPatterson.WellMatchedTransfer`:
`wellMatchedTransfer` and `locallyCharacterCompatible_transferRestriction`.
From `Langlands.BushnellKutzko.CoinductionIntertwining`: `coindOfLe`,
the coinduction from a subgroup \(K\le U\) to \(U\). From Mathlib:
`Subgroup.subgroupOf_sup`, `Subgroup.map_sup` and
`Subgroup.mem_map_equiv`.

From the module
`Langlands.Covering.KazhdanPatterson.SpecialPairSeesawInduction`
(Lemma 3.16 (5) of the source), applied with its pairs
\((H_1,N_1)\) and \((H_2,N_2)\) taken to be \((H_i,N_i)\) and
\((H_i',N_i')\), its \(L_1'\) taken to be \(P_i\) and
its \(L_2\) taken to be \(L_i\): `seesawLagrangian_le`
(\(P_iL_i\le N_i\)), `IsSpecialPair.isLagrangian_sup` (\(P_iL_i\) is a
Lagrangian subgroup of \(N_i\)), `seesawInner_le`
(\(P_iH_i\le H_i'\)), `seesawInnerExtension` (the extension
\(\sigma[\theta_i|_{P_i}]\) of a representation \(\sigma\) of \(H_i\) to
\(P_iH_i\) that is locally-\(\theta_i\) on \(P_i\)),
`seesawInnerInduction`
(\(\operatorname{Ind}_{P_iH_i}^{H_i'}\sigma[\theta_i|_{P_i}]\)),
`locallyCharacterCompatible_seesawInnerInduction` and
`lagrangianInductionSeesawEquiv`:
\[
\operatorname{LI}^{(H_i,N_i)}_{\theta_i}\sigma\;\simeq\;
\operatorname{LI}^{(H_i',N_i')}_{\theta_i'}
\operatorname{Ind}_{P_iH_i}^{H_i'}\sigma[\theta_i|_{P_i}]
\]
for \(\sigma\) locally-\(\theta_i\) on \(P_iL_i\cap H_i\).

## Transport along isomorphisms

- `mem_sup_iff_of_mulEquiv`: let \(\alpha\colon U_1\to U_2\) be an
  isomorphism of subgroups of \(G_1\) and \(G_2\), and let
  \(K_1,K_1'\le U_1\) and \(K_2,K_2'\le U_2\) with
  \(x\in K_1\Leftrightarrow\alpha(x)\in K_2\) and
  \(x\in K_1'\Leftrightarrow\alpha(x)\in K_2'\) for \(x\in U_1\). Then
  \(x\in K_1K_1'\Leftrightarrow\alpha(x)\in K_2K_2'\). The image under
  \(\alpha\) of the join of the subgroups \(K_1\cap U_1\) and
  \(K_1'\cap U_1\) of \(U_1\) is the join of their images
  (`Subgroup.map_sup`), and joins inside \(U_i\) agree with joins in
  \(G_i\) (`Subgroup.subgroupOf_sup`).
- `coindOfLeMulEquivEquiv`: let \(\alpha\colon U_1\to U_2\) be as above
  with \(K_1\le U_1\), \(K_2\le U_2\) and
  \(x\in K_1\Leftrightarrow\alpha(x)\in K_2\), and let \(\rho_1\),
  \(\rho_2\) be representations of \(K_1\), \(K_2\) on the same space
  with \(\rho_2(\alpha(x))=\rho_1(x)\) for \(x\in K_1\). Then
  \(f\mapsto f\circ\alpha^{-1}\) is an equivalence of representations of
  \(U_2\) from \(\bigl(\operatorname{Ind}_{K_1}^{U_1}\rho_1\bigr)\circ\alpha^{-1}\)
  to \(\operatorname{Ind}_{K_2}^{U_2}\rho_2\). It generalizes the
  Library's `Clifford.coindCompEquiv` (module
  `Langlands.Representation.Clifford.Coinduction`), which treats an
  automorphism of one group, to an isomorphism between two groups.
- `mem_iff_of_restriction` (`hH₁`, `hιι'`): \(\iota'\) carries \(H_1\)
  onto \(H_2\): for \(x\in H_1'\), \(x\in H_1\) if and only if
  \(\iota'(x)\in H_2\). If \(x\in H_1\), then
  \(\iota'(x)=\iota(x)\in H_2\); if \(\iota'(x)\in H_2\), then
  \(y=\iota^{-1}(\iota'(x))\in H_1\) has \(\iota'(y)=\iota(y)=\iota'(x)\),
  so \(x=y\).
- `mem_seesawInner_iff` (`hH₁`, `hH₂`, `hP₁`, `hP₂`, `hιι'`, `hιP`):
  \(\iota'\) carries \(P_1H_1\) onto \(P_2H_2\), by the two previous
  items.

## Congruence of the characters

- `congruous_sup_right`: let \(x\in L_1\cap H_1'\). Then \(x\in N_1\)
  (as \(N_1'\le N_1\)) and \(x\in H_1'\), and \(x\) commutes with every
  element of \(N_1\cap H_1'\), since \(x\in N_1'\) centralizes \(H_1'\)
  (field `le_centralizer` of `h₁'`). By
  `mem_of_mem_center_of_isLagrangian`, \(x\in P_1\), and `hιP`, `hθιP`
  give \(\theta_2(\iota'(x))=\theta_1(x)\).
- `congruous_sup`: let \(x\in P_1L_1\cap H_1\). Then \(x\in N_1\)
  (`seesawLagrangian_le`), \(x\in H_1\le H_1'\), and \(x\) commutes with
  every element of \(N_1\cap H_1'\), since \(N_1\) centralizes \(H_1\)
  (field `le_centralizer` of `h₁`). Hence \(x\in P_1\) as before, and
  \(\iota(x)=\iota'(x)\) (`hιι'`) with `hιP`, `hθιP` gives
  \(\theta_2(\iota(x))=\theta_1(x)\).

## Transport of the inner induction

In this section \(\sigma\) is a representation of \(H_1\) that is
locally-\(\theta_1\) on \(P_1L_1\cap H_1\) (`hσ₁`) and such that
\(\sigma\circ\iota^{-1}\) is locally-\(\theta_2\) on \(P_2L_2\cap H_2\)
(`hσ₂`). Both declarations use `h₁`, `h₂`, `hH₁`, `hH₂`, `hP₁`,
`hLagP₁`, `hP₂`, `hLagP₂`, `hιι'`, `hιP`, `hθιP`, `hσ₁` and `hσ₂`.

- `seesawInnerExtension_transport`: the extension
  \((\sigma\circ\iota^{-1})[\theta_2|_{P_2}]\) of
  \(\sigma\circ\iota^{-1}\) to \(P_2H_2\), composed with the
  homomorphism \(P_1H_1\to P_2H_2\) induced by \(\iota'\), is the
  extension \(\sigma[\theta_1|_{P_1}]\). The composite restricts to
  \(\sigma\circ\iota^{-1}\circ\iota=\sigma\) on \(H_1\) (by `hιι'` and
  `locallyCharacterExtension_inclusion_right`) and is
  locally-\(\theta_1\) on \(P_1\), because
  \((\sigma\circ\iota^{-1})[\theta_2|_{P_2}]\) is locally-\(\theta_2\)
  on \(P_2\) (`isLocallyCharacter_locallyCharacterExtension`) and
  \(\theta_2\circ\iota'=\theta_1\) on \(P_1\) (`hθιP`); the uniqueness
  theorem `eq_locallyCharacterExtension` applies.
- `seesawInnerInductionTransportEquiv`: an equivalence of
  representations of \(H_2'\)
  \[
  \bigl(\operatorname{Ind}_{P_1H_1}^{H_1'}\sigma[\theta_1|_{P_1}]\bigr)\circ\iota'^{-1}
  \;\simeq\;
  \operatorname{Ind}_{P_2H_2}^{H_2'}(\sigma\circ\iota^{-1})[\theta_2|_{P_2}],
  \]
  which is `coindOfLeMulEquivEquiv` for \(\alpha=\iota'\),
  \(K_i=P_iH_i\), with `mem_seesawInner_iff` and
  `seesawInnerExtension_transport`.

## The main equivalence

`wellMatchedTransferPairEquiv` composes the following equivalences.
Let \(\sigma=\operatorname{LR}^{(H_1,N_1)}_{\theta_1}\pi\), the
Lagrangian restriction for \((H_1,N_1)\), \(P_1L_1\) and \(\theta_1\);
it is locally-\(\theta_1\) on \(P_1L_1\cap H_1\)
(`locallyCharacterCompatible_lagrangianRestriction`), and
\(\sigma\circ\iota^{-1}\) is locally-\(\theta_2\) on \(P_2L_2\cap H_2\)
(`locallyCharacterCompatible_transferRestriction` with
`congruous_sup`).

1. \(\pi\simeq\operatorname{LI}^{(H_1,N_1)}_{\theta_1}\sigma\)
   (`lagrangianInductionRestrictionEquiv`, using \(A_1\le L_1\le P_1L_1\),
   the injectivity of \(\theta_1\) on \(A_1\) (`hθ₁`), `hAc₁`, `[IsCyclic A₁]`,
   `[Finite A₁]` and `hπ`), followed by
   \(\operatorname{LI}^{(H_1,N_1)}_{\theta_1}\sigma\simeq
   \operatorname{LI}^{(H_1',N_1')}_{\theta_1'}
   \operatorname{Ind}_{P_1H_1}^{H_1'}\sigma[\theta_1|_{P_1}]\)
   (`lagrangianInductionSeesawEquiv` for \(G_1\)).
2. Taking Lagrangian restrictions for \((H_1',N_1')\), \(L_1\) and
   \(\theta_1'\) (`lagrangianRestrictionEquivOfEquiv`) and using
   \(\operatorname{LR}_{\theta_1'}\operatorname{LI}_{\theta_1'}\cong\mathrm{id}\)
   (`lagrangianRestrictionInductionEquiv`, with `hAL₁`, `hθ₁`):
   \(\operatorname{LR}^{(H_1',N_1')}_{\theta_1'}\pi\simeq
   \operatorname{Ind}_{P_1H_1}^{H_1'}\sigma[\theta_1|_{P_1}]\).
3. Composing with \(\iota'^{-1}\) (`equivCompOfEq`) and applying
   `seesawInnerInductionTransportEquiv`:
   \(\operatorname{LR}^{(H_1',N_1')}_{\theta_1'}\pi\circ\iota'^{-1}\simeq
   \operatorname{Ind}_{P_2H_2}^{H_2'}(\sigma\circ\iota^{-1})[\theta_2|_{P_2}]\).
4. Lagrangian induction for \((H_2',N_2')\), \(L_2\) and \(\theta_2'\)
   (`lagrangianInductionEquivOfEquiv`) turns the left side into
   \(T'\pi\), and `lagrangianInductionSeesawEquiv` for \(G_2\), inverted,
   identifies
   \(\operatorname{LI}^{(H_2',N_2')}_{\theta_2'}
   \operatorname{Ind}_{P_2H_2}^{H_2'}(\sigma\circ\iota^{-1})[\theta_2|_{P_2}]\)
   with
   \(\operatorname{LI}^{(H_2,N_2)}_{\theta_2}(\sigma\circ\iota^{-1})=T\pi\).

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Representation Theory 27 (2023),
1041–1087, [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659).

- Lemma 3.20, printed p. 1059 (PDF p. 19): "Suppose that
  \((H_i,N_i)\) and \((H'_i,N'_i)\) are two well-matched special pairs
  for \(G_i\), where \(i=1,2\). Assume that (1) \(H_i\le H'_i\) and
  \(N'_i\le N_i\), for \(i=1,2\). (2) The isomorphism
  \(\iota_{H_1}^{H_2}\) of (3.18) is the restriction of
  \(\iota_{H_1'}^{H_2'}\). (3) \(Z_{N_i\cap H_i'}(G_i)\le H_i\),
  for \(i=1,2\). Let \(\chi_i\) be compatible genuine characters of
  \(Z_{N_i}(G_i)\), for \(i=1,2\). Let \(\chi'_i\) be the restriction of
  \(\chi_i\) to \(Z_{N'_i}(G_i)\). Then, \(\chi'_i\) are compatible
  genuine characters of \(Z_{N'_i}(G_i)\), for \(i=1,2\), and
  \(\mathfrak F_{G_1,H_1,\chi_1}^{G_2,H_2,\chi_2}\) is the restriction of
  \(\mathfrak F_{G_1,H_1',\chi'_1}^{G_2,H_2',\chi'_2}\) to
  \(\mathcal M_{\chi_1}(G_1)\)."
- Proof of Lemma 3.20, printed pp. 1059–1060 (PDF pp. 19–20): "Let
  \(\psi_i\), for \(i=1,2\) be congruous characters of \(H_i\cap N_i\)
  such that \(\psi_i\) and \(\chi_i\) are consistent. Then, by
  (3.20) \(\mathfrak F_{G_1,H_1,\chi_1}^{G_2,H_2,\chi_2}\circ
  \operatorname{LI}_{H_1,\psi_1,N_1}^{G_1,\chi_1}=
  \operatorname{LI}_{H_2,\psi_2,N_2}^{G_2,\chi_2}\circ
  I_{H_1,\psi_1}^{H_2,\psi_2}\). Let \(\psi_1'\) be a character of
  \(H_1'\cap N'_1\) that is consistent with \(\psi_1\). Let \(\psi_2'\)
  be the character of \(H_2'\cap N'_2\) that is congruous to
  \(\psi_1'\). … Then, by Lemma 3.16 parts 5 and 6,
  \(\operatorname{LI}_{H_i,\psi_i,N_i}^{G_i,\chi_i}=
  \operatorname{LI}_{H_i',\psi_i',N'_i}^{G_i,\chi_i'}|_{\mathcal M_{\eta_i}(H_i')}\circ
  \operatorname{LI}_{H_i,\psi_i,N_i\cap H'_i}^{H_i',\eta_i}\),
  for \(i=1,2\). Using the commutative diagram [\(I_{H_1',\eta_1}^{H_2',\eta_2}
  \circ\operatorname{LI}_{H_1,\psi_1}^{H'_1,\eta_1}=
  \operatorname{LI}_{H_2,\psi_2}^{H'_2,\eta_2}\circ
  I_{H_1,\psi_1}^{H_2,\psi_2}\)] it follows that … On the other hand,
  \(\psi'_i\) is consistent with \(\chi_i'\) and therefore, again by
  (3.20) \(\mathfrak F_{G_1,H_1',\chi_1'}^{G_2,H_2',\chi_2'}\circ
  \operatorname{LI}_{H_1',\psi_1',N_1'}^{G_1,\chi_1'}=
  \operatorname{LI}_{H_2',\psi_2',N_2'}^{G_2,\chi_2'}\circ
  I_{H_1',\psi_1'}^{H_2',\psi_2'}\). The lemma follows." (The bracket
  states the diagram, which the source draws.)
- (3.20) in the proof of Proposition 3.19, printed p. 1059 (PDF
  p. 19): the transfer
  \(\mathfrak F_{G_1,H_1,\chi_1}^{G_2,H_2,\chi_2}=
  \operatorname{LI}_{H_2,\psi_2}^{G_2,\chi_2}\circ
  I_{H_1,\psi_1}^{H_2,\psi_2}\circ
  \operatorname{LR}_{H_1,\psi_1}^{G_1,\chi_1}\), where
  \(I_{H_1}^{H_2}\) is induced by the isomorphism
  \(\iota_{H_1}^{H_2}\) of (3.18) (Definition 3.17, printed p. 1058).
- Lemma 3.16 (5), printed p. 1056 (PDF p. 16), and Proposition 3.10 (1),
  printed p. 1051 (PDF p. 11): the identities used in steps 1, 2 and 4
  above.

Correspondence and differences:

- The roles of \((H_i,N_i)\) and \((H_i',N_i')\), of \(\iota\) and
  \(\iota'\), and of \(\chi_i\) and \(\chi_i'\) are those of the source.
  The source's transfers are functors defined by choosing congruous
  characters \(\psi_i\) and, through Proposition 3.10, Lagrangian
  subgroups and characters; here the Lagrangian subgroups \(P_iL_i\) of
  \(N_i\) and \(L_i\) of \(N_i'\) and the characters \(\theta_i\),
  \(\theta_i'\) are given. The source's \(\chi_i\), \(\psi_i\) are the
  restrictions of \(\theta_i\) to \(Z_{N_i}(G_i)\) and \(H_i\cap N_i\),
  and its \(\chi_i'\), \(\psi_i'\) are the restrictions of \(\theta_i'\)
  to \(Z_{N_i'}(G_i)\) and \(H_i'\cap N_i'\). All four are
  restrictions of the one character \(\theta_i\) of \(P_iL_i\), so
  \(\chi_i'\) is the restriction of \(\chi_i\), as in the source. The Lean statement assumes the matching
  `hιP`, `hθιP` of the chosen \(P_i\) and \(\theta_i|_{P_i}\) under
  \(\iota'\), which is how the commutative diagram of the source's proof
  is realized here (`seesawInnerInductionTransportEquiv`); it does not
  prove that such choices exist for given compatible \(\chi_i\).
- Under these hypotheses the congruences needed by both transfers are
  derived (`congruous_sup`, `congruous_sup_right`), and hypothesis (3)
  of the source is not used. The first conclusion of the source, that
  the restrictions \(\chi_i'\) of arbitrary compatible genuine
  characters \(\chi_i\) are compatible, is not formalized.
- The source's well-matched pairs come with conditions over a common
  base group; here only the elementwise matchings `hιN`, `hι'N` used by
  `wellMatchedTransfer` are assumed. Genuineness of \(\chi_1\) is
  replaced by its algebraic consequence used here, the injectivity of
  \(\theta_1'\) on \(A_1\), together with \(A_1\le L_1\).
- The Lean result is an equivalence of representations for each
  \(\pi\) in \(\mathcal M_{\chi_1}(G_1)\) (the hypothesis `hπ`), for the
  chosen Lagrangian subgroups and characters. The equality of functors
  of the source, their naturality and their independence of the choices
  are not formalized here.
- The inner induction \(\operatorname{LI}^{H_i',\eta_i}_{H_i,\psi_i,N_i\cap H_i'}\)
  of the source is `seesawInnerInduction`, the representation
  \(\operatorname{Ind}_{P_iH_i}^{H_i'}\sigma[\theta_i|_{P_i}]\) used in
  the source's proof of Lemma 3.16 (5); the characters \(\eta_i\) do not
  appear in the Lean statements.
- The groups carry no topology and the representations no smoothness
  condition. Induction is coinduction from subgroups of finite index.
