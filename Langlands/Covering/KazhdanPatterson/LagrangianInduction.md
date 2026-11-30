# Lagrangian induction for a special pair

This module formalizes part (1) of Proposition 3.10 of Kaplan, Lapid
and Zou (see Sources) on objects, following the construction of the
Lagrangian induction in its proof. All representations are complex
representations of groups without topology, on arbitrary complex vector
spaces.

Let \(G\) be a group and \(A\), \(H\), \(N\) subgroups of \(G\) forming
a special pair (`h : IsSpecialPair A H N`, module
`Langlands.Covering.KazhdanPatterson.SpecialPair`; \(G\) plays the role
of the source's cover \(\widetilde G\) and \(A\) of its kernel). Let
\(L\) be a subgroup of \(G\) with \(L\le N\) (`hLN`) that is Lagrangian
in \(N\) (`hLag : IsLagrangian (L.subgroupOf N)`, module
`Langlands.Covering.KazhdanPatterson.HeisenbergLagrangian`: its
centralizer in \(N\) is \(L\)). Let \(\theta\colon L\to\mathbb
C^\times\) be a character; for the two isomorphisms below,
\(A\le L\) (`hAL`) and the restriction of \(\theta\) to \(A\) is
injective (`hθ`, \(\theta\) is genuine). The Lagrangian induction of a
representation \(\tau\) of \(H\) that is locally-\(\theta\) on
\(L\cap H\) is
\[
\operatorname{LI}\tau=\operatorname{Ind}_{LH}^{G}\tau[\theta],
\]
where \(\tau[\theta]\) is the extension of Lemma 3.4 of the source to
\(LH\), and the Lagrangian restriction of a representation \(\pi\) of
\(G\) is its \(\theta\)-part \(\pi^{(\theta)}\) along \(L\), as a
representation of \(H\). Then:

- \(\operatorname{LR}(\operatorname{LI}\tau)\cong\tau\)
  (`lagrangianRestrictionInductionEquiv`, hypotheses `h`, `hLN`, `hLag`,
  `hAL`, `hθ`);
- if moreover \(A\) is central (`hAc : A ≤ center G`), finite and
  cyclic (`[IsCyclic A] [Finite A]`), then \(\operatorname{LI}\tau\) is
  locally-\(\chi\) on \(Z_N(G)=N\cap Z(G)\) for the restriction \(\chi\)
  of \(\theta\) (`isLocallyCharacter_lagrangianInduction`), and every
  representation \(\pi\) of \(G\) that is locally-\(\chi\) on \(Z_N(G)\)
  satisfies \(\pi\cong\operatorname{LI}(\operatorname{LR}\pi)\)
  (`lagrangianInductionRestrictionEquiv`);
- \(\operatorname{LR}\pi\) is always locally-\(\theta\) on \(L\cap H\)
  (`locallyCharacterCompatible_lagrangianRestriction`), and local
  \(\theta\)-ness on \(L\cap H\) is local \(\psi\)-ness on \(N\cap H\)
  for the restriction \(\psi\) of \(\theta\)
  (`IsSpecialPair.locallyCharacterCompatible_iff`).

Induction is Mathlib's coinduction `Representation.coind`: \(G\) acts by
right translation on the functions \(f\colon G\to V\) with
\(f(xg)=\tau[\theta](x)f(g)\) for \(x\in LH\). Local \(\theta\)-ness
follows the module
`Langlands.Covering.KazhdanPatterson.LocallyCharacterExtension`:
`LocallyCharacterCompatible L H θ τ` says that every vector is killed by
a power of all the operators \(\tau(z)-\theta(z)\), \(z\in L\cap H\),
with an exponent common to all \(z\), and `IsLocallyCharacter π j χ` is
the same condition along a homomorphism \(j\). The sections below list,
for each result, which of the hypotheses it uses.

## Restricting an equivalence

- `equivCompOfEq`: for monoids \(K\), \(K'\), modules over a commutative
  semiring \(k\) over additive commutative monoids, an equivalence
  \(\varphi\colon\rho\cong\sigma\) of representations of \(K\), a
  homomorphism \(j\colon K'\to K\) and a representation \(\tau\) of
  \(K'\) with \(\sigma(j(x))=\tau(x)\) for all \(x\), the same linear
  equivalence is an equivalence \(\rho\circ j\cong\tau\). The Library's
  `Langlands.Cohomology.HyperextAbutment.equivComp` (module
  `Langlands.Representation.EquivalencePullback`) restricts an
  equivalence along a homomorphism for representations on additive
  groups; Lean does not match its result with `lagrangianRestriction`,
  whose carrier is a submodule with the additive-monoid structure used
  by Mathlib's `Subrepresentation.toRepresentation`. `equivCompOfEq`
  applies directly.

## Lagrangian subgroups of N

Subgroups are read in \(G\). Here `hLN` and `hLag` are assumed, and `h`
where stated.

- `le_centralizer_self_of_isLagrangian`: \(L\) is commutative.
- `mem_of_mem_center_of_isLagrangian` (only `hLag`): an element of \(N\)
  commuting with all of \(N\) lies in \(L\), that is, \(Z(N)\le L\).
- `inf_centralizer_eq_of_isLagrangian`: \(N\cap Z_G(L)=L\), that is,
  \(Z_N(L)=L\).
- `inf_center_le_of_isLagrangian` (only `hLag`): \(N\cap Z(G)\le L\).
  `inf_center_eq_of_isLagrangian`: \(L\cap Z(G)=N\cap Z(G)\).
- `IsSpecialPair.inf_le_of_isLagrangian` (`h`, `hLag`):
  \(H\cap N\le L\), since \(H\cap N\) centralizes \(N\)
  (`IsSpecialPair.inf_le_centralizer_right`, Lemma 3.9 (1)).
  `IsSpecialPair.inf_eq_of_isLagrangian` (`h`): \(L\cap H=N\cap H\).
- `IsSpecialPair.le_of_isLagrangian` (`h`, `hLag`, `hAc`): \(A\le L\),
  since \(A\le N\) and \(A\) is central.
- `IsSpecialPair.centralizer_eq_sup_of_isLagrangian` (`h`):
  \(Z_G(L)=L\sqcup H=LH\). By `IsSpecialPair.centralizer_eq` (Lemma 3.9
  (5), (3.9a), which applies since \(H\cap N\le L\le N\)),
  \(Z_G(L)=Z_N(L)H\), and \(Z_N(L)=L\).
- `IsSpecialPair.le_centralizer_of_le` (`h`, `hLN`): \(L\) centralizes
  \(H\). `IsSpecialPair.le_centralizer_sup_of_isLagrangian` (`h`): \(L\)
  centralizes \(LH\), that is, \(L\le Z(LH)\).

## Exponent

Here only `h` is assumed.

- `IsSpecialPair.index_ne_zero`: \([G:H]\neq0\).
- `IsSpecialPair.pow_index_mem`: \(g^{[G:H]}\in H\) for every \(g\in G\)
  (Mathlib's `Subgroup.pow_index_mem`, since \(H\) is normal).
- `IsSpecialPair.finiteIndex_sup`: \(L\sqcup H\) has finite index for
  every subgroup \(L\).

## Lagrangian extension and induction

Here `h`, `hLN` and `hLag` are assumed, and \(\tau\) is a representation
of \(H\) that is locally-\(\theta\) on \(L\cap H\) (`hτ`).

- `lagrangianExtension`: the representation \(\tau[\theta]\) of
  \(L\sqcup H\), the representation `locallyCharacterExtension` of the
  module `Langlands.Covering.KazhdanPatterson.LocallyCharacterExtension`
  (Lemma 3.4 (1) of the source) with \(Z=L\), which is commutative and
  centralizes \(H\), and exponent \(d=[G:H]\). In it \(z\in L\) acts by
  \(\theta(z)(\theta(z^d)^{-1}\tau(z^d))^{1/d}\). By
  `locallyCharacterExtension_eq_of_exponent` of that module, every other
  nonzero exponent \(d'\) with \(z^{d'}\in H\) for all \(z\in L\) gives
  the same representation.
- `lagrangianExtension_inclusion_right`: \(\tau[\theta]\) restricts to
  \(\tau\) on \(H\). `isLocallyCharacter_lagrangianExtension`:
  \(\tau[\theta]\) is locally-\(\theta\) on \(L\).
- `lagrangianInduction`: \(\operatorname{LI}\tau\), the coinduction of
  \(\tau[\theta]\) along the inclusion of \(L\sqcup H\) into \(G\).

## Lagrangian restriction

Here `h`, `hLN` and `hLag` are assumed, and \(\pi\) is a representation
of \(G\).

- `lagrangianRestriction`: the subrepresentation
  `restrictCharacterPart (L ⊔ H) L _ θ π` of the restriction of \(\pi\)
  to \(LH\) (module
  `Langlands.Covering.KazhdanPatterson.LocallyCharacterInduction`; it is
  defined because \(L\) centralizes \(LH\)), restricted further to
  \(H\). Its space is the \(\theta\)-part \(V^{(\theta)}\) of \(\pi\)
  along \(L\).
- `locallyCharacterCompatible_lagrangianRestriction`: it is
  locally-\(\theta\) on \(L\cap H\), since the \(\theta\)-part is
  locally-\(\theta\) on \(L\)
  (`isLocallyCharacter_restrictCharacterPart`).
- `IsSpecialPair.locallyCharacterCompatible_iff`: a representation of
  \(H\) is locally-\(\theta\) on \(L\cap H\) exactly when it is
  locally-\(\psi\) along the inclusion of \(H\cap N\) into \(H\), for
  the restriction \(\psi\) of \(\theta\) to \(H\cap N\le L\). This is
  the source's category \(M_\psi(H)\).
- `isLocallyCharacter_center_iff` (`hLN`, `hLag` only): a representation
  of \(G\) is locally-\(\chi\) along the inclusion of \(L\cap Z(G)\)
  exactly when it is so along the inclusion of \(N\cap Z(G)\), for the
  restriction \(\chi\) of \(\theta\). This is the source's category
  \(M_\chi(G)\).

## Proposition 3.10 (1)

Here `h`, `hLN`, `hLag`, `hAL` and `hθ` are assumed, and `hAc`,
`[IsCyclic A]` and `[Finite A]` where stated. By
`IsSpecialPair.normal_of_le` (module
`Langlands.Covering.KazhdanPatterson.LocallyCharacterDecomposition`),
\(L\) is normal in \(G\), since \(A\le L\le N\).

- `IsSpecialPair.characterStabilizer_eq_sup` (also `[L.Normal]`): the
  stabilizer \(G_\theta\) of \(\theta\) under conjugation
  (`characterStabilizer`) is \(Z_G(L)\) by
  `IsSpecialPair.characterStabilizer_eq_centralizer` (Lemma 3.9 (6),
  module `Langlands.Covering.KazhdanPatterson.SpecialPairDuality`), and
  \(Z_G(L)=LH\).
- `lagrangianRestrictionInductionEquiv`: an isomorphism
  \(\operatorname{LR}(\operatorname{LI}\tau)\cong\tau\) for \(\tau\)
  locally-\(\theta\) on \(L\cap H\). Since \(L\) is normal, lies in
  \(LH\) and centralizes it, and \(G_\theta\le LH\),
  `characterPartCoindEquiv` (Lemma 3.3 of the source, module
  `Langlands.Covering.KazhdanPatterson.LocallyCharacterInduction`)
  identifies the \(\theta\)-part of the restriction of
  \(\operatorname{LI}\tau\) to \(LH\) with \(\tau[\theta]\), which is
  locally-\(\theta\) on \(L\); restricting to \(H\) by `equivCompOfEq`
  gives \(\tau\).
- `isLocallyCharacter_lagrangianInduction` (also `hAc`, `[IsCyclic A]`,
  `[Finite A]`): \(\operatorname{LI}\tau\) is locally-\(\chi\) along the
  inclusion of \(N\cap Z(G)\). Coinduction from the finite-index
  subgroup \(LH\) of a representation locally-\(\theta\) on \(L\) is
  locally-\(\theta\) on \(G\) (`isLocallyCharacterOrbit_coind`, Lemma
  3.3), and by `IsSpecialPair.isLocallyCharacterOrbit_iff` ((3.10) of
  the source, with \(M=L\)) this is local \(\chi\)-ness on
  \(L\cap Z(G)\), which is local \(\chi\)-ness on \(N\cap Z(G)\) by
  `isLocallyCharacter_center_iff`.
- `lagrangianInductionRestrictionEquiv` (also `hAc`, `[IsCyclic A]`,
  `[Finite A]`): for \(\pi\) locally-\(\chi\) along the inclusion of
  \(N\cap Z(G)\), an isomorphism
  \(\pi\cong\operatorname{LI}(\operatorname{LR}\pi)\). By (3.10), \(\pi\)
  is locally-\(\theta\) (`IsLocallyCharacterOrbit`), so
  `coindCharacterPartEquiv` (Lemma 3.3) identifies \(\pi\) with the
  coinduction from \(LH\) of the \(\theta\)-part of its restriction to
  \(LH\). That part is locally-\(\theta\) on \(L\), so it equals the
  extension \((\operatorname{LR}\pi)[\theta]\) of its restriction to
  \(H\) (`eq_locallyCharacterExtension_restriction`, Lemma 3.4 (1));
  the Library's `equivOfRepresentationEq` (module
  `Langlands.Representation.Category.Twist`) turns this equality into an
  isomorphism, and `Clifford.coindEquivOfEquiv` (module
  `Langlands.Representation.Clifford.Coinduction`) coinduces it.

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Representation Theory 27 (2023),
1041–1087, [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659).

- Lemma 3.3, printed p. 1046 (PDF p. 6): for \(L\le Z(H)\) normal in
  \(G\) and a character \(\psi\) of \(L\) with \(G_\psi=H\),
  \(\operatorname{Ind}_H^G\colon M_\psi(H)\to M_\psi(G)\) is an
  equivalence with inverse \(\pi\mapsto(\operatorname{Res}^G_H\pi)^{(\psi)}\).
- Lemma 3.4 (1), printed p. 1047 (PDF p. 7): for \(G=HL\) with
  \(L\le Z(G)\), every \(\tau\in M_\psi(H)\) has a unique extension
  \(\tau[\chi]\) to a locally-\(\chi\) representation, given by (3.6)
  \(\tau[\chi](a)=\chi(a)(\psi(a^d)^{-1}\tau(a^d))^{1/d}\) with \(d\neq0\)
  such that \(a^d\in H\).
- Lemma 3.9 (1), (5) and (6), printed p. 1050 (PDF p. 10), proof
  printed pp. 1050–1051 (PDF pp. 10–11).
- Proposition 3.10, printed pp. 1051–1052 (PDF pp. 11–12): for a special
  pair \((H,N)\) and consistent genuine characters \(\chi\) of
  \(N\cap Z(G)=Z_N(G)\) and \(\psi\) of \(N\cap H\), part (1): there is
  an equivalence of categories (3.13)
  \(\operatorname{LI}^{G,\chi}_{H,\psi}\colon M_\psi(H)\to M_\chi(G)\),
  independent of additional choices up to natural equivalence; part
  (3) names an inverse the Lagrangian restriction
  \(\operatorname{LR}^{G,\chi}_{H,\psi}\).
- Proof of Proposition 3.10, printed p. 1052 (PDF p. 12): "The functor
  \(\operatorname{LI}^{G,\chi}_{H,\psi}\) is defined using a choice of a
  Lagrangian subgroup \(L\) of \(N\) and a character \(\theta\) of \(L\)
  that extends the character \(\chi\psi\) of
  \(Z(N)=(N\cap Z(G))(N\cap H)\)." By Lemma 3.9 (1),
  \(L\cap H=N\cap H\) and \(Z(LH)\supset L\); by Lemma 3.4,
  \(\tau\mapsto\tau[\theta]\) is an equivalence
  \(M_\psi(H)\to M_\theta(LH)\); since \(\theta\) is genuine,
  \(G_\theta=Z_G(L)=Z_N(L)H=LH\) by Lemma 3.9 (6) and (3.9a); by Lemma
  3.3 and (3.10), \(\operatorname{Ind}_{LH}^G\colon M_\theta(LH)\to
  M_\theta(G)=M_\chi(G)\) is an equivalence, and
  \(\operatorname{LI}^{G,\chi}_{H,\psi}\tau=\operatorname{Ind}_{LH}^G\tau[\theta]\).

Correspondence and differences:

- The character \(\theta\) of \(L\) is the primary datum; \(\psi\) and
  \(\chi\) are its restrictions to \(N\cap H\) and \(N\cap Z(G)\). The
  existence of \(\theta\) extending a given consistent pair
  \(\chi\psi\), and the independence of \(\operatorname{LI}\) of the
  choices of \(\theta\) (through Lemma 3.6 (5)) and of \(L\) (the
  operators \(T_{L,L'}\) of the proof), are not formalized in this
  module, nor are parts (2)–(9) of the proposition. The module
  `Langlands.Covering.KazhdanPatterson.LagrangianCharacterIndependence`
  proves the independence of the choice of \(\theta\) on objects
  (`lagrangianInductionEquivOfEqOn`).
- Genuineness of \(\theta\) is injectivity on \(A\), with \(A\le L\)
  assumed (`hAL`); `IsSpecialPair.le_of_isLagrangian` derives
  \(A\le L\) when \(A\) is central.
- The equivalence of categories is stated on objects: the module gives
  the two functors on objects and the two isomorphisms
  \(\operatorname{LR}\operatorname{LI}\tau\cong\tau\) and
  \(\pi\cong\operatorname{LI}\operatorname{LR}\pi\). Morphisms,
  naturality and functoriality are not formalized.
- The groups carry no topology and the representations no smoothness
  condition. Induction is coinduction; \(LH\) has finite index in \(G\).
- The source names \(\operatorname{LR}\) only as an inverse of
  \(\operatorname{LI}\); its form \(\pi\mapsto\pi^{(\theta)}|_H\) is
  derived here from the inverse \(\pi\mapsto(\operatorname{Res}^G_{LH}\pi)^{(\theta)}\)
  of Lemma 3.3 followed by restriction from \(LH\) to \(H\), the inverse
  of \(\tau\mapsto\tau[\theta]\) in Lemma 3.4 (1).
- The exponent of (3.6) is fixed to \(d=[G:H]\) for all \(a\in L\).
- The arguments of the sections on Lagrangian subgroups and on the
  exponent are derived here, expanding the source's references to Lemma
  3.9 (1) and (3.9a).
