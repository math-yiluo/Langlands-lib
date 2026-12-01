# Special pairs with \(H_1\le H_2\) and \(N_2\le N_1\)

This module proves parts (1)–(4) of Lemma 3.16 of Kaplan, Lapid and Zou
(see Sources): the relations between two special pairs
\((H_1,N_1)\) and \((H_2,N_2)\) with \(H_1\le H_2\) and \(N_2\le N_1\).
These parts are statements about subgroups only; parts (5) and (6),
which concern Lagrangian induction and characters, are not formalized
here. All groups are abstract groups without topology.

Let \(G\) be a group and \(A\), \(H_1\), \(N_1\), \(H_2\), \(N_2\)
subgroups of \(G\) such that \((H_1,N_1)\) and \((H_2,N_2)\) are special
pairs with kernel \(A\) (`h₁ : IsSpecialPair A H₁ N₁`,
`h₂ : IsSpecialPair A H₂ N₂`), with \(H_1\le H_2\) (`hH`) and
\(N_2\le N_1\) (`hN`). In the source \(G\) is an \(A\)-covering, a
central extension of a base group by the finite cyclic group \(A\);
here \(G\) is any group and \(A\) a subgroup. Some results also assume
that \(A\) is central, finite and cyclic (`hAc : A ≤ center G`,
`[IsCyclic A]`, `[Finite A]`), as it is in the source, or only that
\(A\) is normal (`[A.Normal]`); each result below lists the hypotheses
it uses.

`IsSpecialPair A H N` (module
`Langlands.Covering.KazhdanPatterson.SpecialPair`) says: \(A\le H\),
\(H\) is normal of finite index in \(G\), \(A\le N\), every commutator
\([g,n]\) with \(g\in G\), \(n\in N\) lies in \(A\), \(N\) centralizes
\(H\), and \(Z_G(H\cap N)=NH\). Products of subgroups are written as
joins `⊔`. For subgroups \(X\), \(Y\) of \(G\), \(Z_G(Y)\) is the
centralizer `centralizer (Y : Set G)` of \(Y\) in \(G\), and
\(Z_X(Y)=X\cap Z_G(Y)\) is `X ⊓ centralizer (Y : Set G)`; for \(Y=G\)
this is \(Z_X(G)=X\cap Z(G)\), written `X ⊓ center G`. The centre
\(Z(K)\) of a subgroup \(K\), viewed in \(G\), is
`(center K).map K.subtype`.

Following the source, write
\[
N_1'=N_1\cap H_2,\qquad N_1''=N_1\cap Z(H_2),\qquad
N_{1,2}'=N_1'N_2,\qquad N_{1,2}''=N_1''N_2 .
\]
The module defines \(N_1''\) as `seesawCenterPart N₁ H₂`
(`N₁ ⊓ (center H₂).map H₂.subtype`) and \(N_{1,2}''\) as
`seesawSubgroup N₁ H₂ N₂` (`seesawCenterPart N₁ H₂ ⊔ N₂`); both are
abbreviations. \(N_1'\) and \(N_{1,2}'\) are written out as `N₁ ⊓ H₂`
and `(N₁ ⊓ H₂) ⊔ N₂`. The theorem `seesawCenterPart_eq_inf_centralizer`
(no hypotheses) proves
\(N_1''=N_1'\cap Z_G(H_2)=Z_{N_1'}(H_2)\), from
`map_subtype_center`. (The source prints \(Z_{N_1}(H_2)\) here, which
is a typo; see the end of the Sources section.) The results are:

- Part (1): \(N_1'\) and \(N_2\) commute, and
  \(N_1'\cap N_2=N_2\cap H_2=Z(N_1')\cap Z(N_2)\)
  (`IsSpecialPair.inf_le_centralizer_of_le_left`, hypothesis `h₂`;
  `IsSpecialPair.inf_inf_eq_of_le`, hypotheses `h₂`, `hN`).
- Part (2): \((H_1,N_1')\) is a special pair in \(H_2\)
  (`IsSpecialPair.isSpecialPair_inf_of_le`, hypotheses `h₁`, `hH`),
  \(H_1\cap N_1'=H_1\cap N_1\) (`inf_inf_eq_inf_of_le`, hypothesis
  `hH`), and \(Z(N_1')=N_1''(N_1\cap H_1)\)
  (`IsSpecialPair.center_inf_eq_of_le`, hypotheses `h₁`, `hH`, `hAc`,
  `[IsCyclic A]`, `[Finite A]`).
- Part (3): \((H_2,N_{1,2}'')\) is a special pair in \(G\)
  (`IsSpecialPair.isSpecialPair_sup_of_le`, hypotheses `h₁`, `h₂`,
  `[A.Normal]`), with (3.17a)
  \[
  H_2\cap N_{1,2}''=N_1''=Z(H_2)\cap N_1'
  =Z_{N_1''}(G)(N_2\cap H_2)=Z_{N_1'}(G)(N_2\cap H_2)
  \]
  (`IsSpecialPair.inf_sup_eq_of_le`, hypotheses `h₂`, `hN`;
  `inf_map_center_eq_inf_inf`, no hypotheses;
  `IsSpecialPair.inf_center_eq_sup_inf_of_le`, hypotheses `h₁`, `h₂`,
  `hN`, `hAc`, `[IsCyclic A]`, `[Finite A]`), and the first equality
  \(Z_{N_{1,2}''}(G)=Z_{N_1}(G)\) of (3.17b)
  (`IsSpecialPair.sup_inf_center_eq_of_le`, hypotheses `h₂`, `hN`,
  `hAc`, `[IsCyclic A]`, `[Finite A]`). The second equality
  \(Z_{N_1}(G)=Z_{N_2}(G)Z_{N_1'}(G)\) of (3.17b) is the Library's
  `IsSpecialPair.inf_center_eq_sup_of_le` (module
  `Langlands.Covering.KazhdanPatterson.SpecialPairCompatibility`)
  applied to \((H_2,N_2)\) and \(N_2\le N_1\), under that theorem's
  hypotheses `h₂`, `hN`, `hAc`, `[IsCyclic A]` and `[Finite A]`
  (\(A\) central, finite and cyclic); it is not restated here.
- Part (4): \(N_{1,2}'\) is coisotropic in \(N_1\), that is,
  \(Z_{N_1}(N_{1,2}')=Z(N_{1,2}')\)
  (`IsSpecialPair.inf_centralizer_sup_eq_of_le`, hypotheses `h₂`,
  `hN`), and (3.17c)
  \(Z(N_{1,2}')=Z(N_1')Z(N_2)=Z(N_1)(N_2\cap H_2)\)
  (`IsSpecialPair.center_sup_eq_sup_center_of_le`, hypothesis `h₂`;
  `IsSpecialPair.center_sup_eq_center_sup_inf_of_le`, hypotheses `h₁`,
  `h₂`, `hH`, `hN`, `hAc`, `[IsCyclic A]`, `[Finite A]`).

## Library results used

From `Langlands.Covering.KazhdanPatterson.SpecialPair`:
`map_subtype_center` (\(Z(K)=K\cap Z_G(K)\)),
`IsSpecialPair.le_centralizer`, `IsSpecialPair.centralizer_inf` and
`IsSpecialPair.commutator_mem` (fields of `IsSpecialPair`),
`IsSpecialPair.inf_le_centralizer_right` (\(H\cap N\) centralizes
\(N\)), `IsSpecialPair.le_centralPreimage`, `maxSpecial`,
`IsSpecialPair.le_maxSpecial` and `IsSpecialPair.of_le`
(Lemma 3.9 (3): \((H,N'')\) is special for \(N\le N''\le N_{\max}\),
where \(N_{\max}\) is the centralizer of \(H\) in the preimage of the
centre of \(G/A\)). From `Langlands.Covering.KazhdanPatterson.SpecialPairDuality`:
`IsSpecialPair.index_centralizer_eq_relIndex_center` (Lemma 3.9 (4):
\([G:Z_G(N')]=[N':Z_{N'}(G)]\) for \(N'\le N\)),
`IsSpecialPair.index_sup_eq` ((3.9e):
\([G:NH]=[N\cap H:Z_{N\cap H}(G)]\), among others),
`IsSpecialPair.center_eq` ((3.9f): \(Z(N)=Z_N(G)(N\cap H)\)) and
`IsSpecialPair.subgroupOf` (Lemma 3.9 (8), (3.12)). From
`Langlands.Covering.KazhdanPatterson.LagrangianInduction`:
`IsSpecialPair.index_ne_zero`. From
`Langlands.Covering.KazhdanPatterson.HeisenbergLagrangian`:
`normal_of_commutator_mem_le` (a subgroup containing \(A\) whose
commutators with \(G\) lie in \(A\) is normal), used to write elements
of \(K\,N\) as products.

## Two group-theoretic lemmas

- `mem_centralizer_sup`: an element centralizing two subgroups \(K\),
  \(M\) centralizes \(K\sqcup M\). The subgroup generated by \(K\) and
  \(M\) lies in the centralizer of the element.
- `eq_inf_center_sup_of_relIndex_eq`: for subgroups \(K\le M\) of \(G\)
  such that the indices \([M:Z_M(G)]\) and \([K:Z_K(G)]\) are equal
  and finite, \(M=Z_M(G)\,K\). The Lean hypotheses are the equality
  `hidx` of the natural-number relative indices
  `(center G).relIndex M = (center G).relIndex K` and `hne`, that the
  latter is nonzero; Mathlib's natural-number `relIndex` is \(0\) for
  infinite index, so `hne` is the finiteness condition. Write
  \(C=Z(G)\). Mathlib's `Subgroup.relIndex_sup_right` gives
  \([KC:C]=[K:K\cap C]\) and \([MC:C]=[M:M\cap C]\); these are equal and
  finite, so \([MC:KC]=1\) by `Subgroup.relIndex_mul_relIndex`, and
  \(M\le KC\) (`Subgroup.relIndex_eq_one`). An element \(x=kc\in M\)
  with \(k\in K\), \(c\in C\) has \(c=k^{-1}x\in M\). (The same
  argument, for special pairs, proves the Library's
  `IsSpecialPair.inf_le_sup_of_le`.)

## Part (1)

- `IsSpecialPair.inf_le_centralizer_of_le_left` (`h₂`):
  \(N_1'=N_1\cap H_2\le Z_G(N_2)\), since \(N_2\) centralizes \(H_2\).
- `IsSpecialPair.inf_inf_eq_of_le` (`h₂`, `hN`): the first equality
  \(N_1\cap H_2\cap N_2=H_2\cap N_2\) holds because \(N_2\le N_1\). For
  the second, an element of \(H_2\cap N_2\) lies in \(N_1'\) and
  centralizes \(N_1'\le H_2\) (as \(N_2\) centralizes \(H_2\)), and it
  lies in \(Z(N_2)\) by `IsSpecialPair.inf_le_centralizer_right`;
  conversely an element of \(Z(N_1')\cap Z(N_2)\) lies in
  \(H_2\cap N_2\).

## Part (2)

- `IsSpecialPair.isSpecialPair_inf_of_le` (`h₁`, `hH`): the statement
  is `IsSpecialPair (A.subgroupOf H₂) (H₁.subgroupOf H₂)
  ((N₁ ⊓ H₂).subgroupOf H₂)`, that is, the special pair condition
  inside the group \(H_2\). Since \((N_1\cap H_2)\cap H_2=N_1\cap H_2\),
  it is `IsSpecialPair.subgroupOf` for \((H_1,N_1)\) and the subgroup
  \(H_2\supseteq H_1\).
- `inf_inf_eq_inf_of_le` (`hH`): \(H_1\cap(N_1\cap H_2)=H_1\cap N_1\)
  since \(H_1\le H_2\).
- `IsSpecialPair.center_inf_eq_of_le` (`h₁`, `hH`, `hAc`,
  `[IsCyclic A]`, `[Finite A]`): inside \(H_2\), the kernel
  \(A\cap H_2=A\) is central, cyclic and finite (transported along
  Mathlib's `Subgroup.subgroupOfEquivOfLe`). So (3.9f) for the special
  pair \((H_1,N_1')\) in \(H_2\) gives
  \(Z(N_1')=(N_1'\cap Z(H_2))(H_1\cap N_1')\), an equality of subgroups
  of \(H_2\). Mapping into \(G\) along the inclusion of \(H_2\) and using
  \(H_1\cap N_1'=H_1\cap N_1\) and
  \(N_1'\cap Z(H_2)=N_1\cap Z(H_2)=N_1''\) gives the statement.

## Part (3)

- `IsSpecialPair.inf_le_inf_center_of_le` (`h₂`, `hN`):
  \(N_2\cap H_2\le N_1''\), since \(N_2\le N_1\) and \(N_2\)
  centralizes \(H_2\).
- `IsSpecialPair.isSpecialPair_sup_of_le` (`h₁`, `h₂`, `[A.Normal]`;
  neither `hH` nor `hN` is used): \(N_{1,2}''\) contains \(N_2\), and
  both of its factors lie in \(N_{\max}\) for \(H_2\) (`maxSpecial A H₂`):
  \(N_1''\) centralizes \(H_2\) and lies in \(N_1\), whose commutators
  with \(G\) lie in \(A\) (`IsSpecialPair.le_centralPreimage` for
  \((H_1,N_1)\)), and \(N_2\le N_{\max}\)
  (`IsSpecialPair.le_maxSpecial` for \((H_2,N_2)\)). So
  `IsSpecialPair.of_le` for \((H_2,N_2)\) applies.
- `IsSpecialPair.inf_sup_eq_of_le` (`h₂`, `hN`): \(N_1''\le H_2\)
  gives \(N_1''\le H_2\cap N_{1,2}''\). Conversely, \(N_2\) is normal
  (`normal_of_commutator_mem_le`), so an element of
  \(H_2\cap N_{1,2}''\) is a product \(ab\) with \(a\in N_1''\),
  \(b\in N_2\); then \(b=a^{-1}(ab)\in H_2\cap N_2\le N_1''\).
- `inf_map_center_eq_inf_inf`: \(N_1''=Z(H_2)\cap N_1'\), since
  \(Z(H_2)\le H_2\).
- `inf_map_center_inf_center_eq`: \(Z_{N_1''}(G)=Z_{N_1'}(G)\); an
  element of \(N_1\cap H_2\) central in \(G\) is central in \(H_2\).
- `IsSpecialPair.centralizer_inf_center_eq_of_le` (`h₂`, `hN`):
  \(Z_G(N_1'')=N_2H_2\). Since \(N_2\cap H_2\le N_1''\),
  \(Z_G(N_1'')\le Z_G(H_2\cap N_2)=N_2H_2\) (last field of `h₂`);
  conversely \(N_2\) centralizes \(N_1''\le H_2\), and \(H_2\)
  centralizes \(N_1''\le Z(H_2)\).
- `IsSpecialPair.inf_center_eq_sup_inf_of_le` (`h₁`, `h₂`, `hN`,
  `hAc`, `[IsCyclic A]`, `[Finite A]`): the third and fourth
  equalities of (3.17a). By Lemma 3.9 (4) for \((H_1,N_1)\) and
  \(N_1''\le N_1\), \([G:Z_G(N_1'')]=[N_1'':Z_{N_1''}(G)]\); by the
  previous item and (3.9e) for \((H_2,N_2)\),
  \([G:Z_G(N_1'')]=[G:N_2H_2]=[N_2\cap H_2:Z_{N_2\cap H_2}(G)]\), which
  is nonzero because \(N_2H_2\) contains \(H_2\), of finite index. Then
  `eq_inf_center_sup_of_relIndex_eq` for \(N_2\cap H_2\le N_1''\) gives
  \(N_1''=Z_{N_1''}(G)(N_2\cap H_2)\), and
  `inf_map_center_inf_center_eq` gives the fourth equality.
- `IsSpecialPair.sup_inf_center_eq_of_le` (`h₂`, `hN`, `hAc`,
  `[IsCyclic A]`, `[Finite A]`): \(N_{1,2}''\le N_1\) gives one
  inclusion. Conversely,
  \(Z_{N_1}(G)=Z_{N_2}(G)Z_{N_1'}(G)\)
  (`IsSpecialPair.inf_center_eq_sup_of_le`), and both factors lie in
  \(N_{1,2}''\), the second because \(Z_{N_1'}(G)=Z_{N_1''}(G)\).

## Part (4)

- `IsSpecialPair.inf_centralizer_sup_eq_of_le` (`h₂`, `hN`): an element
  \(x\) of \(N_1\) centralizing \(N_{1,2}'\) centralizes
  \(H_2\cap N_2\le N_{1,2}'\), so \(x\in Z_G(H_2\cap N_2)=N_2H_2\).
  Writing \(x=yn\) with \(y\in H_2\), \(n\in N_2\) (\(N_2\) is normal),
  \(y=xn^{-1}\in N_1\cap H_2\), so \(x\in N_{1,2}'\) and \(x\) lies in
  \(Z(N_{1,2}')=N_{1,2}'\cap Z_G(N_{1,2}')\). The reverse inclusion
  holds because \(N_{1,2}'\le N_1\).
- `IsSpecialPair.center_sup_eq_sup_center_of_le` (`h₂`): since
  \(N_1'\) and \(N_2\) commute (part (1)), an element \(ab\) of
  \(Z(N_{1,2}')\) with \(a\in N_1'\), \(b\in N_2\) has \(a\in Z(N_1')\)
  and \(b\in Z(N_2)\) (cancel \(b\), respectively \(a\), in the
  commutation relations); conversely elements of \(Z(N_1')\) and of
  \(Z(N_2)\) centralize both \(N_1'\) and \(N_2\), hence their join
  (`mem_centralizer_sup`).
- `IsSpecialPair.center_sup_eq_center_sup_inf_of_le` (`h₁`, `h₂`, `hH`,
  `hN`, `hAc`, `[IsCyclic A]`, `[Finite A]`): by the previous item,
  part (2), (3.17a) and (3.9f) for \((H_2,N_2)\),
  \[
  Z(N_{1,2}')=Z_{N_1'}(G)(N_2\cap H_2)(H_1\cap N_1)\cdot
  Z_{N_2}(G)(H_2\cap N_2),
  \]
  and \(Z_{N_1'}(G)\), \(Z_{N_2}(G)\le Z_{N_1}(G)\le Z(N_1)\) and
  \(H_1\cap N_1\le Z(N_1)\) ((3.9f) for \((H_1,N_1)\)), so
  \(Z(N_{1,2}')\le Z(N_1)(N_2\cap H_2)\). Conversely \(Z(N_1)\)
  centralizes \(N_{1,2}'\le N_1\), so it lies in
  \(Z_{N_1}(N_{1,2}')=Z(N_{1,2}')\) by the first item, and
  \(N_2\cap H_2\le Z(N_2)\le Z(N_{1,2}')\).

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Representation Theory 27 (2023),
1041–1087, [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659).

- Lemma 3.9, printed p. 1050 (PDF p. 10): part (3) (\(N\le N_{\max}\)
  and \((H,N'')\) special for \(N\le N''\le N_{\max}\)), part (4) (the
  commutator pairing \(G/Z_G(N')\times N'/Z_{N'}(G)\to A\), so
  \(N'/Z_{N'}(G)\simeq\operatorname{PD}(G/Z_G(N'))\)), part (5) with
  (3.9e) and (3.9f), and part (8), (3.12).
- Lemma 3.16, printed p. 1056 (PDF p. 16), parts (1)–(4): "Let
  \((H_1,N_1)\), \((H_2,N_2)\) be two special pairs in \(G\). Assume
  that \(H_1\le H_2\) and \(N_2\le N_1\). Let \(N_1'=N_1\cap H_2\),
  \(N_{1,2}'=N_1'N_2\), \(N_1''=Z_{N_1}(H_2)=N_1\cap Z(H_2)\),
  \(N_{1,2}''=N_1''N_2\). Then, (1) The groups \(N_1'\) and \(N_2\)
  commute and their intersection is \(N_2\cap H_2=Z(N_1')\cap
  Z(N_2)\). (2) \((H_1,N_1')\) is a special pair in \(H_2\) with
  \(H_1\cap N_1'=H_1\cap N_1\) and \(Z(N_1')=N_1''(N_1\cap H_1)\).
  (3) \((H_2,N_{1,2}'')\) is a special pair in \(G\) with (3.17a)
  \(H_2\cap N_{1,2}''=N_1''=Z(H_2)\cap
  N_1'=Z_{N_1''}(G)(N_2\cap H_2)=Z_{N_1'}(G)(N_2\cap H_2)\) and (3.17b)
  \(Z_{N_{1,2}''}(G)=Z_{N_1}(G)=Z_{N_2}(G)Z_{N_1'}(G)\). (4)
  \(N_{1,2}'\) is coisotropic in \(N_1\), i.e.,
  \(Z_{N_1}(N_{1,2}')=Z(N_{1,2}')\). Moreover, (3.17c)
  \(Z(N_{1,2}')=Z(N_1')Z(N_2)=Z(N_1)(N_2\cap H_2)\)."
- Proof of Lemma 3.16, printed p. 1057 (PDF p. 17): "Part 1 is clear.
  Part 2 follows from (3.12) and (3.9f)"; the special pair
  \((H_2,N_{1,2}'')\) from \(N_{1,2}''\le Z_G(H_2)\),
  \(p(N_{1,2}'')\le Z(\underline G)\) and \(Z_G(H_2\cap N_{1,2}'')\le
  Z_G(N_2\cap H_2)=N_2H_2=N_{1,2}''H_2\); the first equality of (3.17a)
  "since \(N_1''\le H_2\) and \(H_2\cap N_2\le N_1''\)"; Lemma 3.9 (4)
  for \((H_1,N_1)\) and \(N'=N_1''\), \(Z_G(N_1'')=N_2H_2\) and (3.9e)
  for \((H_2,N_2)\), giving \(N_1''/Z_{N_1''}(G)\simeq(N_2\cap
  H_2)/Z_{N_2\cap H_2}(G)\), "Thus,
  \(N_1''=Z_{N_1''}(G)(N_2\cap H_2)\). Finally,
  \(Z_{N_1''}(G)=Z_{N_1'}(G)\)"; (3.17b) from (3.9h); part (4) from
  \(Z_{N_1}(N_{1,2}')\le Z_{N_1}(H_2\cap N_2)=N_1\cap N_2H_2=N_{1,2}'\),
  the commutation of \(N_1'\) and \(N_2\), and
  \(Z(N_1')=N_1''(N_1\cap H_1)=Z_{N_1'}(G)(N_2\cap
  H_2)(N_1\cap H_1)\le Z(N_1)(N_2\cap H_2)\).

Correspondence and differences:

- The source writes \(N_1''=Z_{N_1}(H_2)=N_1\cap Z(H_2)\). The middle
  expression is a typo: with the source's convention
  \(Z_X(Y)=X\cap Z_G(Y)\) (§2, printed p. 1043), \(Z_{N_1}(H_2)\)
  contains \(N_2\), which centralizes \(H_2\), and can be strictly
  larger than \(N_1\cap Z(H_2)\). For example, let \(G\) be cyclic of
  order 4 and \(A=H_1=H_2\) its subgroup of order 2, with
  \(N_1=N_2=G\); both pairs are special because \(G\) is abelian and
  \(H_iN_i=G\), but \(Z_{N_1}(H_2)=G\) while \(N_1\cap Z(H_2)=H_2\).
  The source's proof of the first equality of (3.17a) (printed p. 1057)
  uses \(N_1''\le H_2\), which holds for \(N_1\cap Z(H_2)\). The
  module defines \(N_1''\) as \(N_1\cap Z(H_2)\), with \(Z(H_2)\) the
  centre of \(H_2\), and proves
  \(N_1\cap Z(H_2)=Z_{N_1\cap H_2}(H_2)=Z_{N_1'}(H_2)\)
  (`seesawCenterPart_eq_inf_centralizer`), the corrected form of the
  printed identity.
- "Special pair in \(H_2\)" in part (2) is the special pair condition
  for the subgroups `A.subgroupOf H₂`, `H₁.subgroupOf H₂` and
  `(N₁ ⊓ H₂).subgroupOf H₂` of the group \(H_2\).
- The source's condition \(p(N_{1,2}'')\le Z(\underline G)\), for the
  projection \(p\) onto the base group \(\underline G=G/A\), is the
  condition that all commutators of \(N_{1,2}''\) with \(G\) lie in
  \(A\) (`centralPreimage`, `maxSpecial`); its statement in Lean needs
  \(A\) normal (`[A.Normal]`).
- The last equality of part (2), the third and fourth equalities of
  (3.17a), both equalities of (3.17b) (the second one through the
  Library's `IsSpecialPair.inf_center_eq_sup_of_le`) and the second
  equality of (3.17c) assume \(A\) central, finite and cyclic
  (`hAc`, `[IsCyclic A]`, `[Finite A]`), as the source's
  \(A\)-coverings are; the other statements do not.
- Derived steps: \(M=Z_M(G)K\) from the equality of the indices
  \([M:Z_M(G)]=[K:Z_K(G)]\), where the source writes "Thus", is the
  counting argument of `eq_inf_center_sup_of_relIndex_eq`; in part (4)
  the inclusion \(Z(N_1)\le Z(N_{1,2}')\) is deduced from the
  coisotropy statement, as the source's "by the above" indicates.
- Parts (5) and (6) of Lemma 3.16 are not formalized in this module.
