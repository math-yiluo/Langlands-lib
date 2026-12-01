# Lagrangian induction in stages for special pairs with \(H_1\le H_2\) and \(N_2\le N_1\)

This module formalizes the identity at the end of the proof of
Lemma 3.16 (5) of Kaplan, Lapid and Zou (see Sources),
\[
\operatorname{LI}_{H_2,N_2}\operatorname{LI}^{H_2}_{H_1,N_1'}\tau
=\operatorname{LI}_{H_1,N_1}\tau ,
\]
for one choice of Lagrangian subgroups and of a character, as an
equivalence of representations. All groups are abstract groups without
topology, and representations are complex representations on arbitrary
vector spaces.

Let \(G\) be a group and \(A\), \(H_1\), \(N_1\), \(H_2\), \(N_2\)
subgroups of \(G\) such that \((H_1,N_1)\) and \((H_2,N_2)\) are special
pairs with kernel \(A\) (`h₁ : IsSpecialPair A H₁ N₁`,
`h₂ : IsSpecialPair A H₂ N₂`), with \(H_1\le H_2\) (`hH`) and
\(N_2\le N_1\) (`hN`). Write \(N_1'=N_1\cap H_2\) (`N₁ ⊓ H₂`). Let
\(L_1'\) be a Lagrangian subgroup of \(N_1'\) (`hL₁' : L₁' ≤ N₁ ⊓ H₂`,
`hLag₁' : IsLagrangian (L₁'.subgroupOf (N₁ ⊓ H₂))`) and \(L_2\) a
Lagrangian subgroup of \(N_2\) (`hL₂ : L₂ ≤ N₂`,
`hLag₂ : IsLagrangian (L₂.subgroupOf N₂)`), and put \(L_1=L_1'L_2\)
(`L₁' ⊔ L₂`). Let \(\theta\) be a character of \(L_1\)
(`θ : (L₁' ⊔ L₂ : Subgroup G) →* ℂˣ`) and \(\tau\) a representation of
\(H_1\) on a complex vector space \(V\) that is locally-\(\theta\) on
\(L_1\cap H_1\) (`hτ : LocallyCharacterCompatible (L₁' ⊔ L₂) H₁ θ τ`).
Write \(\theta_1'\) and \(\theta_2\) for the restrictions of \(\theta\)
to \(L_1'\) and \(L_2\). In the source \(G\) is an \(A\)-covering, a
central extension of a base group by the finite cyclic group \(A\);
here \(G\) is any group and \(A\) a subgroup, and no result of this
module assumes anything about \(A\) beyond the special pair conditions.
Each result below lists the hypotheses it uses.

`IsSpecialPair A H N` (module
`Langlands.Covering.KazhdanPatterson.SpecialPair`) says: \(A\le H\),
\(H\) is normal of finite index in \(G\), \(A\le N\), every commutator
\([g,n]\) with \(g\in G\), \(n\in N\) lies in \(A\), \(N\) centralizes
\(H\), and \(Z_G(H\cap N)=NH\). `IsLagrangian L` for a subgroup \(L\)
of a group \(N\) (module
`Langlands.Covering.KazhdanPatterson.HeisenbergLagrangian`) is
\(Z_N(L)=L\), condition (b) of Lemma 3.6 (5) of the source, which the
source uses to define Lagrangian subgroups. Products of subgroups are
written as joins `⊔`, and \(Z_G(Y)\) is `centralizer (Y : Set G)`. A
representation is locally-\(\chi\) on a subgroup \(Z\) if every vector
is killed by a power of \(\pi(z)-\chi(z)\), uniformly in \(z\in Z\)
(`IsLocallyCharacter`; `LocallyCharacterCompatible Z H χ ρ` for a
representation \(\rho\) of \(H\) is the same condition on \(Z\cap H\);
module `Langlands.Covering.KazhdanPatterson.LocallyCharacterExtension`).
For a special pair \((H,N)\), a Lagrangian subgroup \(L\) of \(N\), a
character \(\theta\) of \(L\) and a representation \(\tau\) of \(H\)
that is locally-\(\theta\) on \(L\cap H\), the Library defines the
extension \(\tau[\theta]\) of \(\tau\) to \(LH\) that is
locally-\(\theta\) on \(L\) (`lagrangianExtension`, the extension of
the source's Lemma 3.4) and the Lagrangian induction
\(\operatorname{Ind}_{LH}^G\tau[\theta]\) (`lagrangianInduction`), with
\(\operatorname{Ind}\) realized as coinduction (`Representation.coind`);
both are in `Langlands.Covering.KazhdanPatterson.LagrangianInduction`.
The same convention is used below: every \(\operatorname{Ind}\) is a
coinduction from a subgroup of finite index.

The results are:

- `IsSpecialPair.isLagrangian_sup` (`h₂`, `hN`, `hL₁'`, `hLag₁'`,
  `hL₂`, `hLag₂`): \(L_1=L_1'L_2\) is a Lagrangian subgroup of
  \(N_1\), and `IsSpecialPair.sup_inf_le_left` (same hypotheses):
  \(L_1\cap H_2\le L_1'\), so that \(L_1\cap H_2=L_1'\).
- `seesawInnerExtension` (`h₁`, `hL₁'`, `hLag₁'`, `hτ`): the extension
  \(\tau[\theta_1']\) of \(\tau\) from \(H_1\) to \(L_1'H_1\) that is
  locally-\(\theta_1'\) on \(L_1'\).
- `seesawInnerInduction` (`h₁`, `hH`, `hL₁'`, `hLag₁'`, `hτ`): the
  representation \(\operatorname{Ind}_{L_1'H_1}^{H_2}\tau[\theta_1']\)
  of \(H_2\), which the source's proof uses as
  \(\operatorname{LI}^{H_2}_{H_1,N_1'}\tau\) for the special pair
  \((H_1,N_1')\) in \(H_2\) (see the differences at the end).
- `locallyCharacterCompatible_seesawInnerInduction` (`h₁`, `h₂`, `hH`,
  `hN`, `hL₁'`, `hLag₁'`, `hL₂`, `hLag₂`, `hτ`):
  \(\operatorname{Ind}_{L_1'H_1}^{H_2}\tau[\theta_1']\) is
  locally-\(\theta_2\) on \(L_2\cap H_2\), so its Lagrangian induction
  for \((H_2,N_2)\), \(L_2\) and \(\theta_2\) is defined.
- `lagrangianInductionSeesawEquiv` (`h₁`, `h₂`, `hH`, `hN`, `hL₁'`,
  `hLag₁'`, `hL₂`, `hLag₂`, `hτ`): the main result, an equivalence of
  representations of \(G\)
  \[
  \operatorname{Ind}_{L_1H_1}^G\tau[\theta]\;\simeq\;
  \operatorname{Ind}_{L_2H_2}^G
  \bigl(\operatorname{Ind}_{L_1'H_1}^{H_2}\tau[\theta_1']\bigr)[\theta_2],
  \]
  stated as `(lagrangianInduction h₁ … θ τ hτ).Equiv
  (lagrangianInduction h₂ hL₂ hLag₂ θ₂ (seesawInnerInduction …) …)`
  with \(\theta_2\) written `θ.comp (Subgroup.inclusion le_sup_right)`.
  The left side is the Library's Lagrangian induction for
  \((H_1,N_1)\), \(L_1\) and \(\theta\); the right side is the
  Library's Lagrangian induction for \((H_2,N_2)\), \(L_2\) and
  \(\theta_2\) of `seesawInnerInduction`.

The intermediate declarations are described in the sections below.

## Library results used

From `Langlands.Covering.KazhdanPatterson.SpecialPair`: the fields
`IsSpecialPair.normal`, `IsSpecialPair.le_centralizer`,
`IsSpecialPair.commutator_mem`, `IsSpecialPair.le_right` and
`IsSpecialPair.centralizer_inf`. From
`Langlands.Covering.KazhdanPatterson.HeisenbergLagrangian`:
`normal_of_commutator_mem_le` (here: \(N_2\) is normal in \(G\)) and
`conjCharacter_apply`. From
`Langlands.Covering.KazhdanPatterson.LagrangianInduction`:
`le_centralizer_self_of_isLagrangian` (a Lagrangian subgroup is
commutative), `inf_centralizer_eq_of_isLagrangian`
(\(N\cap Z_G(L)=L\) for \(L\) Lagrangian in \(N\)),
`IsSpecialPair.inf_le_of_isLagrangian` (\(H\cap N\le L\)),
`IsSpecialPair.index_ne_zero`, `IsSpecialPair.pow_index_mem`,
`IsSpecialPair.finiteIndex_sup`, `lagrangianExtension`,
`lagrangianExtension_inclusion_right`,
`isLocallyCharacter_lagrangianExtension` and `lagrangianInduction`.
From `Langlands.Covering.KazhdanPatterson.LagrangianInductionSymmetries`:
`eq_lagrangianExtension` (a representation of \(LH\) that restricts to
\(\tau\) on \(H\) and is locally-\(\theta\) on \(L\) is
\(\tau[\theta]\)). From
`Langlands.Covering.KazhdanPatterson.LagrangianCharacterIndependence`:
`lagrangianExtensionEquiv` (an equivalence \(\sigma\simeq\tau\) of
representations of \(H\) that are locally-\(\theta\) on \(L\cap H\)
gives an equivalence \(\sigma[\theta]\simeq\tau[\theta]\)). From
`Langlands.Covering.KazhdanPatterson.LocallyCharacterExtension`:
`IsLocallyCharacter`, `LocallyCharacterCompatible`,
`locallyCharacterExtension`, `eq_locallyCharacterExtension` (the
uniqueness in the source's Lemma 3.4 (1)) and
`locallyCharacterCompatible_of_isLocallyCharacter`. From
`Langlands.Covering.KazhdanPatterson.SpecialPairCompatibility`:
`LocallyCharacterCompatible.comp_inclusion`. From
`Langlands.Covering.KazhdanPatterson.LocallyCharacterInduction`:
`isLocallyCharacterOrbit_coind` (the coinduction to \(G\) of a
representation of \(H\) that is locally-\(\psi\) on \(L\le H\), \(L\)
normal, is spanned by the translates of its locally-\(\psi\) part),
`map_characterPart_le`, `IsLocallyCharacterOrbit` and
`isLocallyCharacter_iff_characterPart_eq_top`. From
`Langlands.Covering.KazhdanPatterson.SpecialPairSeesaw`:
`mem_centralizer_sup` (an element centralizing two subgroups
centralizes their join). From
`Langlands.BushnellKutzko.CoinductionIntertwining`: `subgroupOfRep`,
`coindOfLe` (coinduction from \(K\) to \(U\) for \(K\le U\)) and
`coindRestrictEquiv` (Mackey restriction for a single double coset: if
\(\Gamma=PU\) and \(P\cap U=Q\), the restriction to \(U\) of
\(\operatorname{Ind}_P^\Gamma\sigma\) is
\(\operatorname{Ind}_Q^U\sigma|_Q\)). From
`Langlands.VirtualRepresentation.ExactInductionTransitivity`:
`FiniteRep.coindTransEquiv` (transitivity of coinduction). From
`Langlands.Representation.Clifford.Coinduction`:
`Clifford.coindEquivOfEquiv` (coinduction of an equivalence). From
`Langlands.Representation.Category.Twist`: `equivOfRepresentationEq`
(an equality of representations on one space as an equivalence). From
Mathlib: `LinearEquiv.conjAlgEquiv` and `Subgroup.subgroupOfEquivOfLe`.

## General lemmas

- `apply_eq_conjAlgEquiv_of_equiv`: for an equivalence
  \(e:\rho\simeq\sigma\) of representations of a group \(K\),
  \(\sigma(g)=e\circ\rho(g)\circ e^{-1}\) (Mathlib's
  `LinearEquiv.conjAlgEquiv`). This is the intertwining property of
  \(e\) applied to \(e^{-1}v\).
- `LocallyCharacterCompatible.of_equiv`: if \(\rho\) is
  locally-\(\chi\) on \(Z\cap H\) and \(\rho\simeq\sigma\) as
  representations of \(H\), then \(\sigma\) is locally-\(\chi\) on
  \(Z\cap H\). Conjugation by \(e\) is an algebra isomorphism fixing
  scalars, so
  \((\sigma(z)-\chi(z))^m=e\circ(\rho(z)-\chi(z))^m\circ e^{-1}\), and
  the exponent \(m\) that works for \(e^{-1}w\) under \(\rho\) works
  for \(w\) under \(\sigma\).
- `isLocallyCharacter_coind_of_le_center`: for a subgroup \(H\) of
  finite index (`[H.FiniteIndex]`), a subgroup \(L\le H\) (`hLH`) that
  lies in the centre of \(G\) (`hLc`), a character \(\psi\) of \(L\)
  and a representation \(\tau\) of \(H\) that is locally-\(\psi\) on
  \(L\) (`hτ`), the coinduction of \(\tau\) to \(G\) is
  locally-\(\psi\) on \(L\). Since \(L\) is central it is normal, and
  `isLocallyCharacterOrbit_coind` writes the coinduced space as the sum
  of the translates \(\pi(g)\) of its locally-\(\psi\) part;
  `map_characterPart_le` puts each translate into the part for the
  conjugate character \(y\mapsto\psi(g^{-1}yg)\), which is \(\psi\)
  because \(L\) is central.
- `isLagrangian_subgroupOf_of_inf_centralizer_eq`: if
  \(N\cap Z_G(L)=L\) (`h`), then \(L\) is a Lagrangian subgroup of
  \(N\). This is the converse of the Library's
  `inf_centralizer_eq_of_isLagrangian`; the hypothesis gives \(L\le N\),
  and the centralizer of \(L\) inside \(N\) is compared with \(L\)
  elementwise.

## The Lagrangian subgroup \(L_1=L_1'L_2\)

- `seesawLagrangian_le` (`hN`, `hL₁'`, `hL₂`): \(L_1\le N_1\).
- `IsSpecialPair.sup_le_centralizer_sup` (`h₂`, `hL₁'`, `hLag₁'`,
  `hL₂`, `hLag₂`): \(L_1\) is commutative. \(L_1'\) and \(L_2\) are
  commutative (`le_centralizer_self_of_isLagrangian`), and
  \(L_2\le N_2\) centralizes \(H_2\supseteq L_1'\); then
  `mem_centralizer_sup` applies.
- `IsSpecialPair.isLagrangian_sup` (`h₂`, `hN`, `hL₁'`, `hLag₁'`,
  `hL₂`, `hLag₂`): by `isLagrangian_subgroupOf_of_inf_centralizer_eq`
  it suffices that \(N_1\cap Z_G(L_1)=L_1\); the inclusion \(\supseteq\)
  is the two previous items. Let \(x\in N_1\) centralize \(L_1\). Then
  \(x\) centralizes \(L_2\supseteq H_2\cap N_2\)
  (`IsSpecialPair.inf_le_of_isLagrangian`), so
  \(x\in Z_G(H_2\cap N_2)=N_2H_2\) (field `centralizer_inf` of `h₂`).
  \(N_2\) is normal in \(G\) by `normal_of_commutator_mem_le` from the
  fields `commutator_mem` (\([G,N_2]\le A\)) and `le_right`
  (\(A\le N_2\)) of `h₂`, so \(x=yn\) with \(y\in H_2\), \(n\in N_2\).
  Then \(y=xn^{-1}\in N_1\cap H_2\) (as \(N_2\le N_1\)), and \(y\)
  centralizes \(L_1'\) because \(x\) does and \(n\in N_2\) centralizes
  \(L_1'\le H_2\) (field `le_centralizer` of `h₂`: \(N_2\) centralizes
  \(H_2\)); so \(y\in L_1'\) (`inf_centralizer_eq_of_isLagrangian`).
  Likewise \(n\in N_2\) centralizes \(L_2\), because \(x\) does and
  \(y\in H_2\) commutes with \(L_2\le N_2\) (again `le_centralizer` of
  `h₂`); so \(n\in L_2\). Hence \(x=yn\in L_1\). Of the hypotheses
  `h₁` and `h₂`, only `h₂` is used, through its fields
  `centralizer_inf`, `commutator_mem`, `le_right` and `le_centralizer`.
- `IsSpecialPair.sup_inf_le_left` (same hypotheses): an element of
  \(L_1\cap H_2\) lies in \(N_1\cap H_2\) and centralizes \(L_1'\)
  (as \(L_1\) is commutative), so it lies in \(L_1'\) by
  `inf_centralizer_eq_of_isLagrangian`.

## The inner induction

- `seesawInner_le` (`hH`, `hL₁'`): \(L_1'H_1\le H_2\), and
  `seesawOuter_le` (`hH`, `hL₁'`): \(L_1H_1\le L_2H_2\).
- `seesawInnerExtension` (`h₁`, `hL₁'`, `hLag₁'`, `hτ`) is the Library's
  `locallyCharacterExtension` for \(L_1'\) and \(H_1\): \(L_1'\le
  N_1\) centralizes \(H_1\) (field `le_centralizer` of `h₁`), \(L_1'\)
  is commutative, and the exponent is \(d=[G:H_1]\), which is nonzero
  and satisfies \(g^d\in H_1\) for all \(g\in G\)
  (`IsSpecialPair.index_ne_zero`, `IsSpecialPair.pow_index_mem`); \(\tau\)
  is locally-\(\theta_1'\) on \(L_1'\cap H_1\) by
  `LocallyCharacterCompatible.comp_inclusion`. By
  `eq_locallyCharacterExtension` it is the only extension of \(\tau\)
  to \(L_1'H_1\) that is locally-\(\theta_1'\) on \(L_1'\), so it does
  not depend on the exponent used.
- `seesawInnerInduction` (`h₁`, `hH`, `hL₁'`, `hLag₁'`, `hτ`) is
  `coindOfLe` of `seesawInnerExtension` along \(L_1'H_1\le H_2\): the
  coinduction from the subgroup \(L_1'H_1\) of \(H_2\) to \(H_2\).
- `seesawInnerExtension_eq` (`h₁`, `h₂`, `hN`, `hL₁'`, `hLag₁'`, `hL₂`,
  `hLag₂`, `hτ`): \(\tau[\theta_1']\) is the restriction from
  \(L_1H_1\) to \(L_1'H_1\) of the Lagrangian extension \(\tau[\theta]\)
  for \((H_1,N_1)\) and \(L_1\). The restriction is \(\tau\) on \(H_1\)
  (`lagrangianExtension_inclusion_right`) and locally-\(\theta_1'\) on
  \(L_1'\) (`isLocallyCharacter_lagrangianExtension`), so
  `eq_locallyCharacterExtension` applies.

## The outer induction

All declarations in this section use the hypotheses `h₁`, `h₂`, `hH`,
`hN`, `hL₁'`, `hLag₁'`, `hL₂`, `hLag₂` and `hτ`.

- `isLocallyCharacter_seesawOuter`:
  \(\operatorname{Ind}_{L_1H_1}^{L_2H_2}\tau[\theta]\) is
  locally-\(\theta_2\) on \(L_2\). Inside the group \(L_2H_2\), the
  subgroup \(L_2\) is central (it is commutative and centralizes
  \(H_2\)), it lies in \(L_1H_1\), which has finite index
  (`IsSpecialPair.finiteIndex_sup`), and \(\tau[\theta]\) is
  locally-\(\theta_2\) on it (`isLocallyCharacter_lagrangianExtension`);
  so `isLocallyCharacter_coind_of_le_center` applies, after transport
  along Mathlib's `Subgroup.subgroupOfEquivOfLe`.
- `seesawMackeyEquiv`: the restriction to \(H_2\) of
  \(\operatorname{Ind}_{L_1H_1}^{L_2H_2}\tau[\theta]\) is equivalent to
  \(\operatorname{Ind}_{L_1'H_1}^{H_2}\tau[\theta_1']\). This is
  `coindRestrictEquiv` with \(\Gamma=L_2H_2\), \(P=L_1H_1\), \(U=H_2\),
  \(Q=L_1'H_1\). Its hypotheses: an element \(x=lk\in L_1H_1\)
  (\(l\in L_1\), \(k\in H_1\); \(H_1\) is normal) with \(x\in H_2\) has
  \(l=xk^{-1}\in L_1\cap H_2\le L_1'\) (`IsSpecialPair.sup_inf_le_left`),
  so \(x\in L_1'H_1\); and every element of \(L_2H_2\) is a product
  \(lu\) with \(l\in L_2\le L_1H_1\) and \(u\in H_2\) (\(H_2\) is
  normal). The restriction of \(\tau[\theta]\) to \(Q\) is
  \(\tau[\theta_1']\) by `seesawInnerExtension_eq`, which gives the
  second factor through `equivOfRepresentationEq` and
  `Clifford.coindEquivOfEquiv`.
- `locallyCharacterCompatible_seesawInnerInduction`: the restriction
  to \(H_2\) of \(\operatorname{Ind}_{L_1H_1}^{L_2H_2}\tau[\theta]\) is
  locally-\(\theta_2\) on \(L_2\cap H_2\)
  (`locallyCharacterCompatible_of_isLocallyCharacter` and
  `isLocallyCharacter_seesawOuter`), and this passes to
  \(\operatorname{Ind}_{L_1'H_1}^{H_2}\tau[\theta_1']\) along
  `seesawMackeyEquiv` (`LocallyCharacterCompatible.of_equiv`).
- `seesawOuterEquiv`: an equivalence of representations of \(L_2H_2\)
  \[
  \operatorname{Ind}_{L_1H_1}^{L_2H_2}\tau[\theta]\simeq
  \bigl(\operatorname{Ind}_{L_1'H_1}^{H_2}\tau[\theta_1']\bigr)[\theta_2],
  \]
  the right side being the Lagrangian extension for \((H_2,N_2)\),
  \(L_2\) and \(\theta_2\). By `eq_lagrangianExtension` and
  `isLocallyCharacter_seesawOuter`, the left side is the Lagrangian
  extension of its own restriction to \(H_2\); `lagrangianExtensionEquiv`
  carries `seesawMackeyEquiv` to the extensions.
- `lagrangianInductionSeesawEquiv`: transitivity of coinduction
  (`FiniteRep.coindTransEquiv`) writes
  \(\operatorname{Ind}_{L_1H_1}^G\) as
  \(\operatorname{Ind}_{L_2H_2}^G\operatorname{Ind}_{L_1H_1}^{L_2H_2}\),
  and `Clifford.coindEquivOfEquiv` applies
  \(\operatorname{Ind}_{L_2H_2}^G\) to `seesawOuterEquiv`.

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Representation Theory 27 (2023),
1041–1087, [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659).

- Lemma 3.16 (5), printed p. 1056 (PDF p. 16): "Let \(\chi_1\) and
  \(\psi_1\) be consistent genuine characters of \(Z_{N_1}(G)\) and
  \(N_1\cap H_1\). Let \(\psi_2\) be a character of \(N_2\cap H_2\)
  that is consistent with the character \(\chi_1\psi_1\) of
  \(Z(N_1)=Z_{N_1}(G)(N_1\cap H_1)\). Let \(\chi_1'\) be the
  restriction of \(\chi_1\) to \(Z_{N_1'}(G)\) and let \(\eta\) be the
  character \(\chi_1'\psi_2\) of \(N_1''\). Then, we have a natural
  equivalence of functors
  \(\operatorname{LI}^{G,\chi_1}_{H_1,\psi_1,N_1}
  =\operatorname{LI}^{G,\chi_1}_{H_2,\eta,N_{1,2}''}\circ
  \operatorname{LI}^{H_2,\eta}_{H_1,\psi_1,N_1'}:
  \mathcal M_{\psi_1}(H_1)\to\mathcal M_{\chi_1}(G)\). Moreover,
  \(\operatorname{LI}^{G,\chi_1}_{H_2,\eta,N_{1,2}''}\) is the
  restriction of \(\operatorname{LI}^{G,\chi_2}_{H_2,\psi_2,N_2}\) to
  \(\mathcal M_\eta(H_2)\), where \(\chi_2\) is the restriction of
  \(\chi_1\) to \(Z_{N_2}(G)\)."
- Proof of Lemma 3.16, printed pp. 1057–1058 (PDF pp. 17–18): "Let
  \(L_1'\) be a Lagrangian subgroup of \(N_1'\) and let \(L_2\) be a
  Lagrangian subgroup of \(N_2\). … Then, \(L_1=L_1'L_2\) is a
  Lagrangian subgroup of \(N_{1,2}'\), and hence of \(N_1\) since
  \(N_{1,2}'\) is coisotropic. … Note that \(H_1L_1\le H_2L_2\) and
  \(L_1\cap H_2=L_1'L_2\cap H_2=L_1'(L_2\cap H_2)=L_1'\). … Let
  \(\chi=(\chi_1\psi_1)\cdot\psi_2\) be the character of
  \(Z(N_{1,2}')=Z(N_1)(N_2\cap H_2)\) and let \(\theta_1\) be an
  extension of \(\chi\) to a character of \(L_1\). For any
  \(\tau\in\mathcal M_{\psi_1}(H_1)\) consider
  \(\operatorname{Ind}^G_{H_1L_1}\tau[\theta_1]
  =\operatorname{Ind}^G_{H_2L_2}\operatorname{Ind}^{H_2L_2}_{H_1L_1}
  \tau[\theta_1]\). We claim that
  \(\operatorname{Ind}^{H_2L_2}_{H_1L_1}\tau[\theta_1]
  =\bigl(\operatorname{Ind}^{H_2}_{H_1L_1'}\tau[\theta_1']\bigr)[\theta_2]\)
  where \(\theta_1'\) (resp., \(\theta_2\)) is the restriction of
  \(\theta_1\) to \(L_1'\) (resp., \(L_2\)). Indeed, it is enough to
  note that \(\operatorname{Res}^{H_2L_2}_{H_2}
  \operatorname{Ind}^{H_2L_2}_{H_1L_1}\tau[\theta_1]
  =\operatorname{Ind}^{H_2}_{H_1L_1'}\tau[\theta_1']\) since
  \(H_2L_1=H_2L_2\) and \(H_2\cap H_1L_1=H_1(L_1\cap H_2)=H_1L_1'\). It
  follows that \(\operatorname{LI}^{G,\chi_2}_{H_2,\psi_2,N_2}
  \operatorname{LI}^{H_2,\eta}_{H_1,\psi_1,N_1'}\tau
  =\operatorname{LI}^{G,\chi_1}_{H_1,\psi_1,N_1}\tau\)."
- Lemma 3.4 (1), printed p. 1047 (PDF p. 7): the extension
  \(\tau[\chi]\) and its uniqueness; Lemma 3.6 (5), printed p. 1048
  (PDF p. 8): the equivalent conditions defining Lagrangian subgroups.
- §2, printed p. 1044 (PDF p. 4): \(\operatorname{Ind}\) is the
  unnormalized full induction; for groups without topology its
  counterpart is the coinduction used here (all inductions in this
  module are from subgroups of finite index).

Correspondence and differences:

- Algebraic generalization of the source's choices: the Lean results
  hold for every character \(\theta\) of \(L_1\) and every
  representation \(\tau\) of \(H_1\) that is locally-\(\theta\) on
  \(L_1\cap H_1\). The source takes \(\tau\in\mathcal
  M_{\psi_1}(H_1)\) and \(\theta_1\) an extension of
  \(\chi=(\chi_1\psi_1)\psi_2\) from \(Z(N_{1,2}')\) to \(L_1\) for
  consistent genuine characters \(\chi_1\), \(\psi_1\), \(\psi_2\);
  then \(L_1\cap H_1=N_1\cap H_1\)
  (`IsSpecialPair.inf_eq_of_isLagrangian` in
  `Langlands.Covering.KazhdanPatterson.LagrangianInduction`) and
  \(\theta_1\) restricts to \(\psi_1\) there, so \(\tau\) is
  locally-\(\theta_1\) on \(L_1\cap H_1\) and the source's situation is
  the case \(\theta=\theta_1\). The Lean statements do not involve
  \(\chi_1\), \(\psi_1\), \(\psi_2\), \(\eta\) or genuineness.
- The source's \(\operatorname{LI}\) is a functor which, up to
  natural equivalence, does not depend on the choice of a Lagrangian
  subgroup and a character (Proposition 3.10 (1), printed p. 1051, PDF
  p. 11). The Lean result is the object-level identity of the
  proof for the chosen \(L_1'\), \(L_2\), \(L_1=L_1'L_2\) and
  \(\theta\): the Library's `lagrangianInduction` is defined with an
  explicit Lagrangian subgroup and character. The natural equivalence
  of functors in part (5), its formulation through the special pair
  \((H_2,N_{1,2}'')\) and the character \(\eta\) of \(N_1''\), and the
  statement that \(\operatorname{LI}^{G,\chi_1}_{H_2,\eta,N_{1,2}''}\)
  is the restriction of \(\operatorname{LI}^{G,\chi_2}_{H_2,\psi_2,N_2}\)
  are not formalized in this module, and neither is part (6).
- The inner Lagrangian induction
  \(\operatorname{LI}^{H_2,\eta}_{H_1,\psi_1,N_1'}\tau\) is
  `seesawInnerInduction`, the representation
  \(\operatorname{Ind}_{L_1'H_1}^{H_2}\tau[\theta_1']\) of \(H_2\) used in
  the source's proof. It is defined directly with the Library's
  `locallyCharacterExtension` (exponent \([G:H_1]\)) and `coindOfLe`; it
  is not stated as `lagrangianInduction` for the special pair
  `(H₁.subgroupOf H₂, (N₁ ⊓ H₂).subgroupOf H₂)` in \(H_2\), and this
  module does not prove that the two agree.
- Derived step: the source deduces that \(L_1\) is Lagrangian in
  \(N_1\) from the coisotropy of \(N_{1,2}'\) in \(N_1\) and the double
  centralizer property (3.7); the Lean proof of
  `IsSpecialPair.isLagrangian_sup` is the direct argument described
  above. It uses the special pair hypothesis on \((H_2,N_2)\) through
  \(Z_G(H_2\cap N_2)=N_2H_2\), the commutation of \(N_2\) with \(H_2\),
  and the normality of \(N_2\) (derived from \([G,N_2]\le A\le N_2\)),
  together with \(N_2\le N_1\) and the Lagrangian property of \(L_1'\)
  in \(N_1\cap H_2\) and of \(L_2\) in \(N_2\).
- The source's step "it is enough to note" (that an extension is
  determined by its restriction to \(H_2\) and its local character on
  \(L_2\)) is the Library's uniqueness theorem `eq_lagrangianExtension`
  together with `isLocallyCharacter_seesawOuter`; the latter, which the
  source leaves implicit, is the derived argument in the section on the
  outer induction.
