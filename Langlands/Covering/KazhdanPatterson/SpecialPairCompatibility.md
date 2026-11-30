# Compatibility of Lagrangian induction for nested special pairs

This module proves parts (1)–(4) of Lemma 3.14 of Kaplan, Lapid and Zou
(see Sources), part (4) on objects: for two special pairs with the same
first subgroup, the second subgroups determine the same product with
\(H\) and compatible centres, and Lagrangian induction for the larger
pair agrees with Lagrangian induction for the smaller one. All groups
are abstract groups and all representations are complex
representations without topology, on arbitrary complex vector spaces.

Let \(G\) be a group and \(A\), \(H\), \(N_1\), \(N_2\) subgroups of
\(G\) such that \((H,N_1)\) and \((H,N_2)\) are special pairs with
kernel \(A\) (`h₁ : IsSpecialPair A H N₁`,
`h₂ : IsSpecialPair A H N₂`, module
`Langlands.Covering.KazhdanPatterson.SpecialPair`; in the source
\(G\) is an \(A\)-covering, a central extension of a base group by
the finite cyclic group \(A\), while here \(G\) is any group and \(A\)
a subgroup), and
\(N_2\le N_1\) (`hN`). Products of subgroups are written as joins
`⊔`; \(Z_X(G)=X\cap Z(G)\) is `X ⊓ center G`, and the centre
\(Z(N)\) of a subgroup \(N\), viewed in \(G\), is
`(center N).map N.subtype`. The results are:

- Part (1): \(N_1H=N_2H\) and \(N_1=(N_1\cap H)N_2\)
  (`IsSpecialPair.sup_eq_sup_of_le`, `IsSpecialPair.eq_inf_sup_of_le`;
  hypotheses `h₁`, `h₂`, `hN`).
- Part (3): \(Z_{N_1}(G)=Z_{N_2}(G)\,Z_{N_1\cap H}(G)\)
  (`IsSpecialPair.inf_center_eq_sup_of_le`; hypotheses `h₂`, `hN`, and
  \(A\) central (`hAc : A ≤ center G`), finite and cyclic
  (`[IsCyclic A] [Finite A]`)).
- Part (2): \(Z(N_1)=Z_{N_2}(G)\,(N_1\cap H)=Z_{N_1}(G)\,(N_2\cap H)\)
  (`IsSpecialPair.center_eq_sup_inf_of_le`,
  `IsSpecialPair.center_eq_inf_sup_of_le`; hypotheses `h₁`, `h₂`, `hN`,
  `hAc`, `[IsCyclic A]`, `[Finite A]`).
- Part (4), on objects: let \(L_1\le N_1\) (`hL₁`) and \(L_2\le N_2\)
  (`hL₂`) be Lagrangian in \(N_1\) and \(N_2\)
  (`hLag₁ : IsLagrangian (L₁.subgroupOf N₁)`,
  `hLag₂ : IsLagrangian (L₂.subgroupOf N₂)`) with \(L_2\le L_1\)
  (`hL`), let \(\theta_1\colon L_1\to\mathbb C^\times\) be a character
  with restriction \(\theta_2\) to \(L_2\), and let \(\tau\) be a
  representation of \(H\) that is locally-\(\theta_1\) on \(L_1\cap H\)
  (`hτ`). Then \(\tau\) is locally-\(\theta_2\) on \(L_2\cap H\) and
  \[
  \operatorname{Ind}_{L_1H}^{G}\tau[\theta_1]\cong
  \operatorname{Ind}_{L_2H}^{G}\tau[\theta_2]
  \]
  (`lagrangianInductionEquivOfLE`; hypotheses `h₁`, `h₂`, `hL₁`,
  `hLag₁`, `hL₂`, `hLag₂`, `hL`, `hτ`).

The Lagrangian extension \(\tau[\theta]\) (the unique representation of
\(LH\) that restricts to \(\tau\) on \(H\) and is locally-\(\theta\) on
\(L\)) and the Lagrangian induction
\(\operatorname{Ind}_{LH}^G\tau[\theta]\) are `lagrangianExtension` and
`lagrangianInduction` of the module
`Langlands.Covering.KazhdanPatterson.LagrangianInduction`; induction is
Mathlib's coinduction `Representation.coind`.
`LocallyCharacterCompatible Z H χ ρ` and `IsLocallyCharacter π j χ`
(module `Langlands.Covering.KazhdanPatterson.LocallyCharacterExtension`)
say that every vector is killed by a power of all the operators
\(\rho(z)-\chi(z)\), \(z\in Z\cap H\), respectively
\(\pi(j(y))-\chi(y)\), with an exponent common to all \(z\) or \(y\).
`IsLagrangian` is defined in the module
`Langlands.Covering.KazhdanPatterson.HeisenbergLagrangian`.

## Part (1)

- `IsSpecialPair.le_sup_of_isSpecialPair` (`h₁`, `h₂` only):
  \(N_1\le N_2H\). Since \(N_1\) centralizes \(H\) (a field of
  `IsSpecialPair`), it centralizes \(H\cap N_2\), and
  \(Z_G(H\cap N_2)=N_2H\) is the last field of `h₂`.
- `IsSpecialPair.sup_eq_sup_of_le`: \(N_1H=N_2H\), from the previous
  inclusion and \(N_2\le N_1\).
- `IsSpecialPair.eq_inf_sup_of_le`: \(N_1=(H\cap N_1)\,N_2\). Since
  \(H\) is normal, an element \(x\in N_1\le N_2H\) is a product \(ny\)
  with \(n\in N_2\) and \(y\in H\), and \(y=n^{-1}x\in N_1\).

## Parts (2) and (3)

Here `hAc`, `[IsCyclic A]` and `[Finite A]` are assumed. The module
`Langlands.Covering.KazhdanPatterson.SpecialPairDuality` provides, for a
special pair \((H,N)\), Lemma 3.9 (5) of the source as
`IsSpecialPair.index_sup_eq` ((3.9e): \([G:NH]=[N\cap H:Z_{N\cap
H}(G)]\), among others), `IsSpecialPair.center_eq` ((3.9f):
\(Z(N)=Z_N(G)\,(N\cap H)\)) and `IsSpecialPair.center_eq_sup`
((3.9h): \(Z(G)=Z_N(G)\,Z_H(G)\)).

- `IsSpecialPair.inf_center_eq_sup_of_le` (`h₂`, `hN`, `hAc`,
  `[IsCyclic A]`, `[Finite A]`), part (3): by (3.9h) for \((H,N_2)\),
  an element \(z\in Z_{N_1}(G)\) is a product \(ab\) with
  \(a\in Z_{N_2}(G)\) and \(b\in Z_H(G)\), and \(b=a^{-1}z\in N_1\).
- `IsSpecialPair.center_eq_sup_inf_of_le`, part (2), first equality:
  by (3.9f) for \((H,N_1)\) and part (3),
  \(Z(N_1)=Z_{N_2}(G)\,Z_{N_1\cap H}(G)\,(N_1\cap H)=
  Z_{N_2}(G)\,(N_1\cap H)\).
- `IsSpecialPair.map_center_le_of_le`: \(Z(N_2)\le Z(N_1)\), by (3.9f)
  for \((H,N_2)\) and the previous equality.
- `IsSpecialPair.relIndex_inf_eq_of_le`:
  \([N_1\cap H:Z_{N_1\cap H}(G)]=[N_2\cap H:Z_{N_2\cap H}(G)]\), since
  both equal \([G:N_1H]=[G:N_2H]\) by (3.9e) and part (1).
- `IsSpecialPair.inf_le_sup_of_le`:
  \(N_1\cap H\le(N_2\cap H)\,Z_{N_1}(G)\). Write \(C=Z(G)\),
  \(S=H\cap N_1\) and \(T=H\cap N_2\le S\). Since \(C\) is normal,
  Mathlib's `Subgroup.relIndex_sup_right` gives \([TC:C]=[T:T\cap C]\)
  and \([SC:C]=[S:S\cap C]\); these are equal by the previous result
  and nonzero because \(N_1H\) contains \(H\), of finite index. By
  `Subgroup.relIndex_mul_relIndex`, \([SC:C]=[SC:TC]\,[TC:C]\), so
  \([SC:TC]=1\) and \(S\le TC\) (`Subgroup.relIndex_eq_one`). An
  element \(x=tc\in S\) with \(t\in T\), \(c\in C\) has
  \(c=t^{-1}x\in N_1\).
- `IsSpecialPair.center_eq_inf_sup_of_le`, part (2), second equality:
  by (3.9f) for \((H,N_1)\), \(Z(N_1)=Z_{N_1}(G)\,(N_1\cap H)\), and
  \(N_1\cap H\le(N_2\cap H)\,Z_{N_1}(G)\le Z(N_1)\).

## Part (4)

- `coindEquivOfEq`: for subgroups \(K_1=K_2\) of \(G\) and a
  representation \(\rho\) of \(K_1\), the coinductions of \(\rho\) from
  \(K_1\) and of \(\rho\) restricted along \(K_2\hookrightarrow K_1\)
  from \(K_2\) are isomorphic (after substituting \(K_2=K_1\), by the
  Library's `Clifford.coindEquivOfEquiv`, module
  `Langlands.Representation.Clifford.Coinduction`, applied to the
  Library's `equivOfRepresentationEq`, module
  `Langlands.Representation.Category.Twist`).
- `LocallyCharacterCompatible.comp_inclusion`: for subgroups
  \(L_2\le L_1\), a representation of \(H\) that is locally-\(\theta_1\)
  on \(L_1\cap H\) is locally-\(\theta_1|_{L_2}\) on \(L_2\cap H\), with
  the same exponents.
- `IsSpecialPair.sup_eq_sup_of_isLagrangian_le` (`h₂`, `hL₁`, `hLag₁`,
  `hL₂`, `hLag₂`, `hL`): \(L_1H=L_2H\). The Lagrangian subgroup \(L_1\)
  is commutative (`le_centralizer_self_of_isLagrangian`), so
  \(L_1\le Z_G(L_2)\), and \(Z_G(L_2)=L_2H\)
  (`IsSpecialPair.centralizer_eq_sup_of_isLagrangian`, (3.9a), module
  `Langlands.Covering.KazhdanPatterson.LagrangianInduction`).
- `lagrangianExtension_eq_comp_of_le` (`h₁`, `h₂`, `hL₁`, `hLag₁`,
  `hL₂`, `hLag₂`, `hL`, `hτ`): \(\tau[\theta_2]\) on \(L_2H\) is
  \(\tau[\theta_1]\) on \(L_1H=L_2H\), restricted along the inclusion
  \(L_2H\le L_1H\). The restriction of \(\tau[\theta_1]\) agrees with
  \(\tau\) on \(H\) (`lagrangianExtension_inclusion_right`) and is
  locally-\(\theta_2\) on \(L_2\) (from
  `isLocallyCharacter_lagrangianExtension` for \(\theta_1\)), so the
  uniqueness statement `eq_lagrangianExtension` (module
  `Langlands.Covering.KazhdanPatterson.LagrangianInductionSymmetries`;
  Lemma 3.4 (1)) applies.
- `lagrangianInductionEquivOfLE`: `coindEquivOfEq` for \(L_1H=L_2H\),
  followed by the coinduction (`Clifford.coindEquivOfEquiv`) of the
  previous equality.

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Representation Theory 27 (2023),
1041–1087, [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659).

- Lemma 3.4 (1), printed p. 1047 (PDF p. 7): uniqueness of the
  locally-\(\chi\) extension \(\tau[\chi]\).
- Lemma 3.9 (5), printed p. 1050 (PDF p. 10): relations (3.9a)
  \(Z_G(N')=Z_N(N')H\) for \(N\cap H\le N'\le N\), (3.9e)
  \(\operatorname{PD}(G/NH)\simeq Z(N)/Z_N(G)\simeq(N\cap H)/Z_{N\cap
  H}(G)\), (3.9f) \(Z(N)=Z_N(G)(N\cap H)\) and (3.9h)
  \(Z(G)=Z_N(G)Z_H(G)\).
- Proof of Proposition 3.10, printed p. 1052 (PDF p. 12): the functor
  \(\operatorname{LI}^{G,\chi}_{H,\psi}\) is defined by a choice of a
  Lagrangian subgroup \(L\) of \(N\) and a character \(\theta\) of
  \(L\) extending \(\chi\psi\) on \(Z(N)\), as
  \(\operatorname{LI}^{G,\chi}_{H,\psi}\tau=\operatorname{Ind}_{LH}^G
  \tau[\theta]\).
- Lemma 3.14, printed p. 1055 (PDF p. 15): "Suppose that \((H,N_1)\)
  and \((H,N_2)\) are two special pairs in \(G\) such that
  \(N_2\le N_1\). Then, (1) \(N_1H=N_2H\), so that
  \(N_1=(N_1\cap H)N_2\). (2) \(Z(N_1)=(N_2\cap Z(G))(N_1\cap
  H)=(N_1\cap Z(G))(N_2\cap H)\). (3)
  \(Z_{N_1}(G)=Z_{N_2}(G)Z_{H\cap N_1}(G)\). (4) Let \(\psi_1\) and \(\chi_1\) be consistent genuine
  characters of \(N_1\cap H\) and \(N_1\cap Z(G)\). Let
  \(\psi_2\) (resp., \(\chi_2\)) be the restriction of \(\psi_1\)
  (resp., \(\chi_1\)) to \(N_2\cap H\) (resp., \(N_2\cap Z(G)\)). Then, \(\operatorname{LI}^{G,\chi_1}_{H,\psi_1,N_1}\)
  is the restriction of
  \(\operatorname{LI}^{G,\chi_2}_{H,\psi_2,N_2}\) to
  \(M_{\psi_1}(H)\)."
- Proof of Lemma 3.14, printed pp. 1055–1056 (PDF pp. 15–16): the
  inclusion \(Z(N_2)\le Z(N_1)\) via (3.9f); \(N_1\le Z_G(H\cap
  N_2)=N_2H\); \((N_1\cap H)/Z_{N_1\cap H}(G)\simeq(N_2\cap
  H)/Z_{N_2\cap H}(G)\) by (3.9e), "Hence, \(N_1\cap H\le(N_2\cap
  H)(N_1\cap Z(G))\)"; part (3) from (3.9h); for part (4), Lagrangian
  subgroups \(L_2\le L_1\) with \(L_1\le Z_G(L_2)=Z_{N_2}(L_2)H=L_2H\)
  by (3.9a), a character \(\theta_1\) of \(L_1\) extending
  \(\chi_1\psi_1\), its restriction \(\theta_2\) to \(L_2\), and
  "\(\tau[\theta_1]=\tau[\theta_2]\) as representations of
  \(HL_1=HL_2\)".

Correspondence and differences:

- Part (4) is stated for explicit Lagrangian subgroups \(L_2\le L_1\)
  and characters \(\theta_1\), \(\theta_2=\theta_1|_{L_2}\), the choices
  made in the source's proof. The source's characters \(\psi_1\),
  \(\chi_1\) (and \(\psi_2\), \(\chi_2\)) are the restrictions of
  \(\theta_1\) (and \(\theta_2\)) to \(N_1\cap H\) and \(N_1\cap Z(G)\)
  (and \(N_2\cap H\), \(N_2\cap Z(G)\)); "\(\tau\in M_{\psi_1}(H)\)" is
  the hypothesis `hτ`, and \(\tau\in M_{\psi_2}(H)\) is
  `LocallyCharacterCompatible.comp_inclusion`. The existence of a
  Lagrangian subgroup \(L_1\) of \(N_1\) containing \(L_2\), and the
  independence of the Lagrangian induction of the choice of the
  Lagrangian subgroup, are not proved in this module; the hypothesis
  \(N_2\le N_1\) is not used in part (4). The isomorphism is constructed
  for each \(\tau\); its naturality is not formalized. Genuineness of
  the characters is not needed for these statements.
- Parts (2) and (3) assume \(A\) central, finite and cyclic, as the
  source's \(A\)-coverings are; part (1) and part (4) do not.
- Derived steps: the first equality of part (2) is deduced from (3.9f)
  for \((H,N_1)\) and part (3), where the source uses \(Z(N_2)\) and
  (3.9f) for \((H,N_2)\); the inclusion \(N_1\cap H\le(N_2\cap
  H)Z_{N_1}(G)\) is deduced from the equality of the indices by the
  counting argument above, where the source writes "Hence".
- Part (5) of Lemma 3.14 and Lemma 3.13 are not formalized here.
- The groups carry no topology and the representations no smoothness
  condition. Induction is coinduction; \(LH\) has finite index in
  \(G\).
