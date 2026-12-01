# Multiplicities in the induction from H

This module formalizes part (2) of Proposition 3.10 of Kaplan, Lapid and
Zou (see Sources), with its multiplicity \(d\) and the number of
summands. Let \(G\) be a group and \(A\), \(H\), \(N\) subgroups of
\(G\) forming a special pair (`h : IsSpecialPair A H N`, module
`Langlands.Covering.KazhdanPatterson.SpecialPair`; \(G\) plays the role
of the source's covering group and \(A\) of the kernel of the
covering), with \(A\) central (`hAc : A ≤ center G`), finite and cyclic
(`[IsCyclic A] [Finite A]`). Let \(L\) be a subgroup of \(G\) with
\(A\le L\le N\) (`hAL`, `hLN`) that is Lagrangian in \(N\)
(`hLag : IsLagrangian (L.subgroupOf N)`, module
`Langlands.Covering.KazhdanPatterson.HeisenbergLagrangian`: its
centralizer in \(N\) is \(L\)), and let
\(\theta\colon L\to\mathbb C^\times\) be a character injective on \(A\)
(`hθ`). Write \(Z(N)\) for the subgroup
`(centralizer (N : Set G)).subgroupOf L` of \(L\), that is
\(L\cap Z_G(N)\); read in \(G\) it is the centre of \(N\)
(`map_subtype_centralizer_subgroupOf`). Let `ext` choose, for each
character \(\chi\) of \(Z(N)\) that agrees with \(\theta\) on
\(L\cap H\), a character \(\operatorname{ext}\chi\) of \(L\) extending
\(\chi\) (`hext`); such extensions exist by
`exists_comp_centralizer_subtype_eq`. Then for every representation
\(\tau\) of \(H\) on a complex vector space \(V\) that is
locally-\(\theta\) on \(L\cap H\)
(`hτ : LocallyCharacterCompatible L H θ τ`, module
`Langlands.Covering.KazhdanPatterson.LocallyCharacterExtension`),
`coindLagrangianInductionFinEquiv h hLN hLag θ hAL hθ hAc ext hext τ hτ`
is an isomorphism of representations of \(G\)
\[
\operatorname{coind}_H^{G}\tau\;\simeq\;
\bigoplus_{\chi}\ \bigoplus_{i\in\{0,\dots,d-1\}}
\operatorname{coind}_{L\sqcup H}^{G}\tau[\operatorname{ext}\chi],
\qquad d=[N:L],
\]
where \(\chi\) runs over the characters of \(Z(N)\) that agree with
\(\theta\) on \(L\cap H\), and the summand is the Lagrangian induction
`lagrangianInduction h hLN hLag (ext χ) τ _` of the module
`Langlands.Covering.KazhdanPatterson.LagrangianInduction`. Moreover
\(d=[L:Z(N)]\) (`IsSpecialPair.index_centralizer_subgroupOf_eq`), and
\([N:Z(N)]=d^2\) by the Library's `index_center_eq_sq` (module
`Langlands.Covering.KazhdanPatterson.HeisenbergLagrangian`) applied to
`h.isHeisenbergType hAc` and `hLag`. The number of characters \(\chi\)
is \([Z(N):Z(N)\cap H]\)
(`IsSpecialPair.card_centralizer_character_eqOn_inf`).

The left-hand side is Mathlib's coinduction `τ.coind H.subtype`, the
direct sums are Mathlib's `Representation.directSum`, and the index
type of the inner sum is `Fin (L.subgroupOf N).index`. All
representations are complex representations of groups without
topology, on arbitrary complex vector spaces. The two isomorphisms of
the last section take decidable equality from classical logic
(`open scoped Classical`).

## Characters of commutative groups

Here \(B\) is a group whose elements commute (`hB`), \(C\) a subgroup
of \(B\) and \(\chi\colon C\to\mathbb C^\times\) a character.

- `exists_comp_subtype_eq_of_commute hB C χ`: \(\chi\) extends to a
  character of \(B\). This is the Library's
  `CommutatorTwistModel.exists_extend_character` (module
  `Langlands.Representation.CommutatorTwistModel`) with the trivial
  subgroup in the role of the subgroup containing the commutators.
- `card_comp_subtype_eq_of_commute hB C χ` (`[C.FiniteIndex]`): \(\chi\)
  has exactly \([B:C]\) extensions to \(B\). Fixing one extension
  \(\theta_0\), the map \(\theta\mapsto\theta\theta_0^{-1}\) is a
  bijection from the extensions of \(\chi\) onto the characters of \(B\)
  trivial on \(C\), which Mathlib's `MonoidHom.domRestrictHomKerEquiv`
  identifies with the characters of the finite commutative group
  \(B/C\). Since \(\mathbb C\) has enough roots of unity (the Library's
  `hasEnoughRootsOfUnity_complex`), Mathlib's
  `CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity` counts these as
  \(|B/C|=[B:C]\).

## Direct sums of representations

Here \(\rho_i\) and \(\sigma_i\) are representations of \(G\) on
complex vector spaces, indexed by \(i\in\iota\).

- `directSumCongrLeftEquiv ρ e`: for an equivalence
  \(e\colon\iota\simeq\kappa\), the isomorphism
  \(\bigoplus_{i\in\iota}\rho_i\simeq\bigoplus_{k\in\kappa}
  \rho_{e^{-1}(k)}\) (Mathlib's `DirectSum.lequivCongrLeft`).
- `directSumEquivOfEquiv φ`: isomorphisms \(\varphi_i\colon\rho_i\simeq
  \sigma_i\) give
  \(\bigoplus_i\rho_i\simeq\bigoplus_i\sigma_i\) (Mathlib's
  `DFinsupp.mapRange.linearEquiv`).
- `directSumSigmaEquiv ρ`: for representations \(\rho_{i,j}\) indexed by
  the pairs \((i,j)\) with \(j\in\alpha_i\), and decidable equality on
  \(\iota\) and on each \(\alpha_i\), the isomorphism
  \(\bigoplus_{(i,j)}\rho_{i,j}\simeq\bigoplus_i\bigoplus_j\rho_{i,j}\)
  (Mathlib's `DirectSum.sigmaLcurryEquiv`).

## Characters of L and of Z(N)

Here `h`, `hLN`, `hLag` and \(\theta\) are as in the opening paragraph;
\(A\) need not be central, finite or cyclic unless stated.

- `mul_comm_of_isLagrangian hLN hLag`: \(L\) is commutative (the
  Library's `le_centralizer_self_of_isLagrangian` and
  `commute_of_le_centralizer_self`).
- `map_subtype_centralizer_subgroupOf hLN hLag`: the image of \(Z(N)\)
  in \(G\) is the image of the centre of \(N\) (Mathlib's
  `Subgroup.subgroupOf_map_subtype` and the Library's
  `map_subtype_center`); that the centre of \(N\) lies in \(L\) is the
  Library's `mem_of_mem_center_of_isLagrangian`.
- `IsSpecialPair.mem_centralizer_of_mem_inf h hLN z hz`: an element
  \(z\) of \(L\cap H\) centralizes \(N\) (the Library's
  `IsSpecialPair.inf_le_centralizer_right`), so \(L\cap H\le Z(N)\).
- `IsSpecialPair.eqOn_inf_of_comp_subtype_eq h hLN θ hχ hθ'`: a
  character \(\theta'\) of \(L\) extending a character \(\chi\) of
  \(Z(N)\) that agrees with \(\theta\) on \(L\cap H\) agrees with
  \(\theta\) on \(L\cap H\).
- `IsSpecialPair.lagrangianCharacterSigmaEquiv h hLN θ`: the characters
  \(\theta'\) of \(L\) agreeing with \(\theta\) on \(L\cap H\)
  correspond bijectively to the pairs \((\chi,\theta')\) of a character
  \(\chi\) of \(Z(N)\) agreeing with \(\theta\) on \(L\cap H\) and a
  character \(\theta'\) of \(L\) extending \(\chi\); the map sends
  \(\theta'\) to its restriction and itself.
- `IsSpecialPair.finiteIndex_centralizer_subgroupOf h hLN`: \(Z(N)\) has
  finite index in \(L\), because it contains \(L\cap H\) and \(H\) has
  finite index in \(G\).
- `exists_comp_centralizer_subtype_eq hLN hLag χ`: every character of
  \(Z(N)\) extends to \(L\) (`exists_comp_subtype_eq_of_commute`).
- `IsSpecialPair.card_centralizer_character_eqOn_inf h hLN hLag θ`: the
  number of characters of \(Z(N)\) that agree with \(\theta\) on
  \(L\cap H\) is
  `(H.subgroupOf L).relIndex ((centralizer (N : Set G)).subgroupOf L)`,
  that is \([Z(N):Z(N)\cap H]\). They are the extensions to \(Z(N)\) of
  the restriction of \(\theta\) to \(Z(N)\cap H\), counted by
  `card_comp_subtype_eq_of_commute`.
- `IsSpecialPair.finite_comp_centralizer_subtype_eq h hLN hLag χ`: a
  character of \(Z(N)\) has finitely many extensions to \(L\).
- `IsSpecialPair.injective_comp_inclusion_of_eqOn_inf h θ hAL hθ hθ'`:
  a character of \(L\) agreeing with \(\theta\) on \(L\cap H\) is
  injective on \(A\) (which lies in \(H\)), as \(\theta\) is.

Under the further hypotheses `hAc`, `[IsCyclic A]`, `[Finite A]`:

- `IsSpecialPair.index_centralizer_subgroupOf_eq h hLN hLag hAc`:
  \([L:Z(N)]=[N:L]\). Transporting along Mathlib's
  `Subgroup.subgroupOfEquivOfLe hLN` (with
  `Subgroup.index_comap_of_surjective`), \([L:Z(N)]\) is the relative
  index of the centre of \(N\) in `L.subgroupOf N`. By the Library's
  `relIndex_center_eq_index_centralizer` (Lemma 3.6 (3) of the source)
  for the pair of Heisenberg type `h.isHeisenbergType hAc` (Lemma 3.9 (2)
  of the source), it equals the index in \(N\) of the centralizer of
  \(L\), which is \(L\) by `hLag`.
- `IsSpecialPair.card_comp_centralizer_subtype_eq h hLN hLag hAc χ`: a
  character of \(Z(N)\) has exactly \(d=[N:L]\) extensions to \(L\), by
  `card_comp_subtype_eq_of_commute` and the previous item.

## The isomorphisms

- `coindLagrangianInductionMultiplicityEquiv h hLN hLag θ hAL hθ hAc ext hext τ hτ`:
  an isomorphism of representations of \(G\)
  \[
  \operatorname{coind}_H^{G}\tau\;\simeq\;
  \bigoplus_{\chi}\ \bigoplus_{\theta'\supseteq\chi}
  \operatorname{coind}_{L\sqcup H}^{G}\tau[\operatorname{ext}\chi],
  \]
  the inner sum running over the characters \(\theta'\) of \(L\)
  extending \(\chi\). It is the composite of
  1. `coindLagrangianInductionEquiv` of the module
     `Langlands.Covering.KazhdanPatterson.LagrangianInductionDecomposition`:
     \(\operatorname{coind}_H^G\tau\simeq\bigoplus_{\theta'}
     \operatorname{coind}_{L\sqcup H}^{G}\tau[\theta']\), the sum over
     the characters \(\theta'\) of \(L\) agreeing with \(\theta\) on
     \(L\cap H\);
  2. the reindexing `directSumCongrLeftEquiv` along
     `IsSpecialPair.lagrangianCharacterSigmaEquiv`;
  3. on the summand of \((\chi,\theta')\), the Library's
     `lagrangianInductionEquivOfEqOn` (module
     `Langlands.Covering.KazhdanPatterson.LagrangianCharacterIndependence`,
     the independence of the character in Proposition 3.10 (1) of the
     source): \(\operatorname{coind}_{L\sqcup H}^G\tau[\theta']\simeq
     \operatorname{coind}_{L\sqcup H}^G\tau[\operatorname{ext}\chi]\),
     since \(\theta'\) and \(\operatorname{ext}\chi\) both extend
     \(\chi\) and so agree on \(Z(N)\); its hypotheses on \(\theta'\) are
     `IsSpecialPair.injective_comp_inclusion_of_eqOn_inf` and
     `IsSpecialPair.eqOn_inf_of_comp_subtype_eq`;
  4. `directSumSigmaEquiv`.
- `coindLagrangianInductionFinEquiv h hLN hLag θ hAL hθ hAc ext hext τ hτ`:
  the isomorphism of the opening paragraph, obtained from the previous
  one by reindexing each inner sum along an equivalence of the
  extensions of \(\chi\) with `Fin (L.subgroupOf N).index` (Mathlib's
  `Finite.equivFinOfCardEq`, with
  `IsSpecialPair.card_comp_centralizer_subtype_eq`).

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Representation Theory 27 (2023),
1041–1087, [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659).

- Proposition 3.10, printed p. 1051 (PDF p. 11): "Assume that
  \((H,N)\) is a special pair in \(G\) with \([N:Z(N)]=d^2\),
  \(d\ge0\). Let \(\chi\) and \(\psi\) be consistent genuine characters
  of \(N\cap Z(G)=Z_N(G)\) and \(N\cap H\)". Part (2): "For any
  \(\tau\in M_\psi(H)\) we have a natural isomorphism
  \(\operatorname{Ind}_H^G\tau\simeq d\cdot\bigoplus_{\chi'}
  \operatorname{LI}_{H,\psi}^{G,\chi'}\tau\), where \(\chi'\) ranges
  over the characters of \(N\cap Z(G)\) that are consistent with
  \(\psi\) (the number of which is
  \([Z_N(G):Z_{N\cap H}(G)]=[Z(N):N\cap H]\))."
- Proof of Proposition 3.10, printed p. 1052 (PDF p. 12): the functor
  is defined using a Lagrangian subgroup \(L\) of \(N\) and a character
  \(\theta\) of \(L\) that extends the character \(\chi\psi\) of
  \(Z(N)\), by
  \(\operatorname{LI}_{H,\psi}^{G,\chi}\tau=
  \operatorname{Ind}_{LH}^G\tau[\theta]\).
- Proof of Proposition 3.10, printed p. 1053 (PDF p. 13): "Finally,
  using (3.5), \(\operatorname{Ind}_H^G\tau=\operatorname{Ind}_{LH}^G
  \operatorname{Ind}_H^{LH}\tau=\bigoplus_{\chi'}
  \operatorname{Ind}_{LH}^G\tau[\chi']\) where \(\chi'\) ranges over the
  characters of \(L\) extending \(\psi\). As we have already noted, up
  to isomorphism \(\operatorname{Ind}_{LH}^G\tau[\chi']\) depends only
  on the restriction of \(\chi'\) to \(Z(N)\). Part 2 follows since
  \(d=[L:Z(N)]\)."
- Lemma 3.6, printed p. 1048 (PDF p. 8), for \((N,A)\) of Heisenberg
  type: part (3), for a subgroup \(L\) of \(N\) containing \(Z(N)\),
  "\([L:Z(N)]=[N:Z_N(L)]\)"; part (5), for \(L\) abelian, the
  conditions "(a) \([L:Z(N)]=[N:L]\)" and "(b) \(Z_N(L)=L\)" are
  equivalent. Printed p. 1049 (PDF p. 9): a subgroup satisfying these
  conditions is called a Lagrangian subgroup of \(N\), and
  "\([N:Z(N)]\) is a perfect square".
- §3.3, printed p. 1049 (PDF p. 9), for an \(A\)-covering: "We say
  that a character \(\chi\) of \(H\) is genuine if its restriction to
  \(A\) is faithful."

Correspondence and differences:

- `coindLagrangianInductionMultiplicityEquiv` carries out the last two
  sentences of the proof on p. 1053: the summands are grouped by the
  restriction \(\chi\) of \(\theta'\) to \(Z(N)\) and replaced, up to
  isomorphism, by the induction for the chosen extension
  \(\operatorname{ext}\chi\). `coindLagrangianInductionFinEquiv` is the
  statement of part (2) with \(d\) the number of extensions of \(\chi\)
  to \(L\), which is \([N:L]=[L:Z(N)]\), and \([N:Z(N)]=d^2\).
- Indexing of the sum. The source indexes by the characters \(\chi'\)
  of \(Z_N(G)=N\cap Z(G)\) consistent with \(\psi\), and the summand of
  \(\chi'\) is \(\operatorname{Ind}_{LH}^G\tau[\theta]\) with \(\theta\)
  extending the character \(\chi'\psi\) of \(Z(N)\). The module indexes
  by the characters \(\chi\) of \(Z(N)\) agreeing with \(\theta\) on
  \(L\cap H\); in the source's notation these are the characters
  \(\chi'\psi\). The passage between the two indexings, restriction from
  \(Z(N)\) to \(Z_N(G)\), is not in this module. Accordingly the module
  counts the \(\chi\) as \([Z(N):Z(N)\cap H]\), which is the source's
  \([Z(N):N\cap H]\) because \(N\cap H\le Z(N)\)
  (`IsSpecialPair.inf_le_centralizer_right`) and \(Z(N)\le N\); the
  source's first expression \([Z_N(G):Z_{N\cap H}(G)]\) is not in this
  module.
- The character \(\psi\) of \(N\cap H=L\cap H\) does not appear
  separately: it is the restriction of \(\theta\) to \(L\cap H\), and
  \(\tau\in M_\psi(H)\) is `hτ`. The hypothesis `hθ`, that \(\theta\)
  is injective on \(A\), is genuineness of \(\theta\) in the sense of
  §3.3 of the source. Since \(A\le L\cap H\) (\(A\le H\) is part of
  `IsSpecialPair`), every character of \(L\) that agrees with
  \(\theta\) on \(L\cap H\) is genuine as well
  (`IsSpecialPair.injective_comp_inclusion_of_eqOn_inf`); in particular
  so is each \(\operatorname{ext}\chi\)
  (`IsSpecialPair.eqOn_inf_of_comp_subtype_eq`).
- The module works with abstract groups, without topology, and with
  complex representations on arbitrary vector spaces, without a
  smoothness condition; coinduction plays the role of the source's
  induction \(\operatorname{Ind}\) from a subgroup of finite index.
- The isomorphisms are stated for each \(\tau\); their naturality in
  \(\tau\) is not stated. The extensions \(\operatorname{ext}\chi\) are
  a hypothesis of the isomorphisms, where the source takes any
  extension.
- `IsSpecialPair.index_centralizer_subgroupOf_eq` is condition (a) of
  Lemma 3.6 (5) for the Lagrangian subgroup \(L\), obtained from part
  (3) and condition (b). That a character of \(Z(N)\) has exactly
  \([L:Z(N)]\) extensions to \(L\) is used without proof in the last
  sentence of the proof quoted above; it is derived here
  (`card_comp_subtype_eq_of_commute`) from Mathlib's count of the
  characters of a finite commutative group.
