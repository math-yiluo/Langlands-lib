# Lagrangian induction under conjugation and twisting

This module proves, on objects, the first statement of part (5) and
relation (3.14) with its consequences in part (6) of Proposition 3.10
of Kaplan, Lapid and Zou (see Sources): Lagrangian induction commutes
with conjugation by elements of the group and with twisting by
characters of the group. Relation (3.14) is proved for every character
of the group, which generalizes the source's statement for characters
pulled back from the base group of the cover (see the correspondence
below). All representations are complex representations of groups
without topology, on arbitrary complex vector spaces.

Let \(G\) be a group and \(A\), \(H\), \(N\) subgroups of \(G\) forming
a special pair (`h : IsSpecialPair A H N`, module
`Langlands.Covering.KazhdanPatterson.SpecialPair`; \(G\) plays the role
of the source's cover \(\widetilde G\) and \(A\) of its kernel). Let
\(L\) be a subgroup of \(G\) with \(L\le N\) (`hLN`) that is Lagrangian
in \(N\) (`hLag : IsLagrangian (L.subgroupOf N)`: its centralizer in
\(N\) is \(L\)), let \(\theta\colon L\to\mathbb C^\times\) be a
character and \(\tau\) a representation of \(H\) that is
locally-\(\theta\) on \(L\cap H\) (`hτ`). The results are:

- Conjugation (part (5)), for \(L\) and \(H\) normal in \(G\)
  (`[L.Normal] [H.Normal]`) and \(g\in G\): with
  \(\tau^g(x)=\tau(g^{-1}xg)\) and \(\theta^g(y)=\theta(g^{-1}yg)\),
  \[
  \operatorname{Ind}_{LH}^{G}\tau^g[\theta^g]\cong
  \operatorname{Ind}_{LH}^{G}\tau[\theta]
  \]
  (`lagrangianInductionConjEquiv`).
- Twisting ((3.14)), for every character \(\omega\colon G\to\mathbb
  C^\times\) (the source takes \(\omega\) trivial on \(A\)):
  \[
  \operatorname{Ind}_{LH}^{G}(\tau\,\omega|_H)[\theta\,\omega|_L]\cong
  \bigl(\operatorname{Ind}_{LH}^{G}\tau[\theta]\bigr)\,\omega
  \]
  (`lagrangianInductionTwistEquiv`).
- Twisting by characters trivial on \(H\) and \(Z(N)\) (part (6)), when
  moreover \(A\le L\) (`hAL`), \(\theta\) is injective on \(A\) (`hθ`)
  and \(A\) is central (`hAc : A ≤ center G`), finite and cyclic
  (`[IsCyclic A] [Finite A]`): if \(\omega\) is trivial on \(H\)
  (`hωH`) and on \(Z(N)=N\cap Z_G(N)\) (`hωN`), then
  \((\operatorname{Ind}_{LH}^G\tau[\theta])\,\omega\cong
  \operatorname{Ind}_{LH}^G\tau[\theta]\)
  (`twistLagrangianInductionEquiv`), and \(\pi\,\omega\cong\pi\) for
  every representation \(\pi\) of \(G\) that is locally-\(\chi\) on
  \(Z_N(G)=N\cap Z(G)\) for the restriction \(\chi\) of \(\theta\)
  (`hπ`, `twistEquivOfIsLocallyCharacter`). Hence, for such \(\pi\),
  \(\pi\,\omega\cong\pi\,\omega'\) whenever the characters \(\omega\)
  and \(\omega'\) of \(G\) agree on \(H\) and on \(Z(N)\)
  (`twistEquivTwistOfEqOn`). A character trivial on \(H\) is trivial on
  \(A\le H\) (`IsSpecialPair.le_left`).

The Lagrangian extension \(\tau[\theta]\) (the unique representation of
\(LH\) that restricts to \(\tau\) on \(H\) and is locally-\(\theta\) on
\(L\)), the Lagrangian induction
\(\operatorname{LI}_\theta\tau=\operatorname{Ind}_{LH}^G\tau[\theta]\)
and the Lagrangian restriction
\(\operatorname{LR}_\theta\pi=\pi^{(\theta)}|_H\) are
`lagrangianExtension`, `lagrangianInduction` and
`lagrangianRestriction` of the module
`Langlands.Covering.KazhdanPatterson.LagrangianInduction`; induction is
Mathlib's coinduction `Representation.coind`. The twist
\(\rho\,\omega\colon x\mapsto\omega(x)\rho(x)\) is the Library's
`Langlands.twist` (module `Langlands.Representation.Twist.Definitions`).
`IsLocallyCharacter π j χ` (module
`Langlands.Covering.KazhdanPatterson.LocallyCharacterExtension`) says
that every vector is killed by a power of all the operators
\(\pi(j(y))-\chi(y)\), with an exponent common to all \(y\);
`LocallyCharacterCompatible Z H χ ρ` (same module) is the analogous
condition for the operators \(\rho(z)-\chi(z)\), \(z\in Z\cap H\).
`conjCharacter θ g` (module
`Langlands.Covering.KazhdanPatterson.HeisenbergLagrangian`) is
\(y\mapsto\theta(gyg^{-1})\), so \(\theta^g\) is
`conjCharacter θ g⁻¹`, and \(\tau^g\) is
`τ.comp (MulAut.conjNormal g⁻¹).toMonoidHom`.

For a special pair \(H\) is normal in \(G\) (`h.normal`), and \(L\) is
normal in \(G\) whenever \(A\le L\) (`IsSpecialPair.normal_of_le`,
module `Langlands.Covering.KazhdanPatterson.LocallyCharacterDecomposition`);
\(A\le L\) holds when \(A\) is central
(`IsSpecialPair.le_of_isLagrangian`). The sections below list, for each
result, which of the hypotheses it uses.

## Twisting locally-character representations

Here \(k\) is a field and \(V\) a \(k\)-vector space.

- `smul_sub_algebraMap_mul`: \(cX-ac=c(X-a)\) in \(\operatorname{End}_kV\)
  for \(X\in\operatorname{End}_kV\) and \(a,c\in k\).
- `IsLocallyCharacter.twist`: if \(\pi\) is locally-\(\chi\) along
  \(j\colon Y\to K\), then \(\pi\,\omega\) is locally-\(\chi\cdot(\omega\circ j)\)
  along \(j\) for every character \(\omega\) of \(K\), with the same
  exponents: \((\omega(jy)\pi(jy)-\chi(y)\omega(jy))^m=
  \omega(jy)^m(\pi(jy)-\chi(y))^m\).
- `LocallyCharacterCompatible.twist`: likewise, for subgroups \(Z\),
  \(H\) of \(G\) and a character \(\omega\) of \(G\), if \(\rho\) is
  locally-\(\chi\) on \(Z\cap H\), then \(\rho\,\omega|_H\) is
  locally-\(\chi\,\omega|_Z\) there.

## Twisting the Lagrangian induction

Here `h`, `hLN` and `hLag` are assumed, and \(\omega\) is a character
of \(G\).

- `eq_lagrangianExtension`: a representation of \(LH\) that restricts
  to \(\tau\) on \(H\) and is locally-\(\theta\) on \(L\) equals
  \(\tau[\theta]\); this is the uniqueness statement
  `eq_locallyCharacterExtension` (Lemma 3.4 (1)) of the module
  `Langlands.Covering.KazhdanPatterson.LocallyCharacterExtension` for
  the data defining `lagrangianExtension`.
- `lagrangianExtension_twist`:
  \((\tau\,\omega|_H)[\theta\,\omega|_L]=\tau[\theta]\,\omega|_{LH}\),
  by `eq_lagrangianExtension`: the right side restricts to
  \(\tau\,\omega|_H\) on \(H\) and is
  locally-\(\theta\,\omega|_L\) on \(L\) by `IsLocallyCharacter.twist`.
- `lagrangianInductionTwistEquiv`: relation (3.14). The previous
  equality gives
  \(\operatorname{Ind}_{LH}^G(\tau\,\omega|_H)[\theta\,\omega|_L]\cong
  \operatorname{Ind}_{LH}^G(\tau[\theta]\,\omega|_{LH})\) (by the
  Library's `Clifford.coindEquivOfEquiv`, module
  `Langlands.Representation.Clifford.Coinduction`), and the Library's
  `coindTwistEquiv` (module `Langlands.Representation.Twist.Coinduction`)
  identifies the coinduction of a twist by a restricted character with
  the twist of the coinduction.

The remaining results also assume `hAL`, `hθ`, `hAc`, `[IsCyclic A]`
and `[Finite A]`, and that \(\omega(x)=1\) for \(x\in H\) (`hωH`) and
for \(x\in N\) commuting with every element of \(N\) (`hωN`).

- `twistLagrangianInductionEquiv`: the character
  \(\theta\,\omega|_L\) agrees with \(\theta\) on \(Z(N)\) and
  \(\tau\,\omega|_H=\tau\) (the Library's `twist_one`, module
  `Langlands.Representation.Twist.AlgebraProof`). So (3.14) gives
  \((\operatorname{LI}_\theta\tau)\,\omega\cong
  \operatorname{LI}_{\theta\omega|_L}\tau\), and the independence of the
  character (`lagrangianInductionEquivOfEqOn`, module
  `Langlands.Covering.KazhdanPatterson.LagrangianCharacterIndependence`)
  gives \(\operatorname{LI}_{\theta\omega|_L}\tau\cong
  \operatorname{LI}_\theta\tau\). The compatibility of \(\tau\) with
  \(\theta\,\omega|_L\) on \(L\cap H\) comes from
  `IsSpecialPair.locallyCharacterCompatible_of_eqOn` of that module.
- `twistEquivOfIsLocallyCharacter` (also `hπ`): by
  `lagrangianInductionRestrictionEquiv` (Proposition 3.10 (1)),
  \(\pi\cong\operatorname{LI}_\theta(\operatorname{LR}_\theta\pi)\);
  twisting this isomorphism by \(\omega\) (the Library's `twistEquiv`)
  and applying `twistLagrangianInductionEquiv` to
  \(\operatorname{LR}_\theta\pi\) gives \(\pi\,\omega\cong\pi\).
- `twistEquivTwistOfEqOn` (`h`, `hLN`, `hLag`, `hAL`, `hθ`, `hAc`,
  `[IsCyclic A]`, `[Finite A]`, `hπ`, and \(\omega=\omega'\) on \(H\)
  and on \(Z(N)\) in place of `hωH` and `hωN`):
  \(\pi\,\omega=(\pi\,\omega'^{-1}\omega)\,\omega'\) (the Library's
  `twist_twist`), and \(\omega'^{-1}\omega\) is trivial on \(H\) and on
  \(Z(N)\), so `twistEquivOfIsLocallyCharacter` applies.

## Conjugating the Lagrangian induction

- `mem_iff_conj_symm_mem`: for a normal subgroup \(K\) of \(G\),
  \(x\in K\) exactly when \(g^{-1}xg\in K\).
- `LocallyCharacterCompatible.conj` (\(L\), \(H\) normal in \(G\)):
  if \(\tau\) is locally-\(\theta\) on \(L\cap H\), then \(\tau^g\) is
  locally-\(\theta^g\) there, with the same exponents, since
  \(\tau^g(z)-\theta^g(z)=\tau(g^{-1}zg)-\theta(g^{-1}zg)\) and
  \(g^{-1}zg\in L\cap H\).

Here `h`, `hLN`, `hLag` and \(L\), \(H\) normal in \(G\) are assumed,
and \(g\in G\).

- `lagrangianExtension_conj`: \(\tau^g[\theta^g]=\tau[\theta]\circ
  c_g\), where \(c_g\colon LH\to LH\), \(x\mapsto g^{-1}xg\), is the
  Library's `Clifford.restrictAut` of the inverse of the inner
  automorphism of \(g\). The right side restricts to \(\tau^g\) on
  \(H\) and is locally-\(\theta^g\) on \(L\), so the uniqueness
  statement `eq_locallyCharacterExtension` applies.
- `lagrangianInductionConjEquiv`: by the previous equality,
  \(\operatorname{Ind}_{LH}^G\tau^g[\theta^g]\) is the coinduction of
  \(\tau[\theta]\circ c_g\); the Library's `Clifford.coindCompEquiv`
  identifies it with
  \(x\mapsto(\operatorname{Ind}_{LH}^G\tau[\theta])(g^{-1}xg)\), and the
  Library's `innerPullbackEquiv` (module
  `Langlands.Representation.Induction.InnerLeviTransport`), the operator
  of \(g\), is an isomorphism from this conjugate to
  \(\operatorname{Ind}_{LH}^G\tau[\theta]\).

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Representation Theory 27 (2023),
1041–1087, [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659).

- §2, printed p. 1043 (PDF p. 3): \(x^y=y^{-1}xy\) is the conjugation
  of \(x\) by \(y\).
- Lemma 3.4 (1), printed p. 1047 (PDF p. 7): every \(\tau\in
  M_\psi(H)\) has a unique locally-\(\chi\) extension \(\tau[\chi]\) to
  \(G=HL\), for \(L\le Z(G)\) and \(\chi\) extending \(\psi\).
- §3.3, printed p. 1049 (PDF p. 9): \(G\) is an \(A\)-covering
  \(1\to A\to G\xrightarrow{p}\underline G\to1\) of the base group
  \(\underline G\) (underlined in the source), and a character of a
  subgroup \(H\) of \(G\) is genuine if its restriction to \(A\) is
  faithful.
- Proposition 3.10, printed p. 1051 (PDF p. 11): "(5)
  \(\operatorname{LI}^{G,\chi}_{H,\psi^g}(\tau^g)\simeq
  \operatorname{LI}^{G,\chi}_{H,\psi}\tau\) for any
  \(\tau\in M_\psi(H)\) and \(g\in G\)." "(6) For any character
  \(\omega\) of \(\underline G\) we have
  \(\operatorname{LI}^{G,\chi\omega|_{Z_N(G)}}_{H,\psi\omega|_H}
  (\tau\cdot\omega|_H)\simeq(\operatorname{LI}^{G,\chi}_{H,\psi}\tau)
  \cdot\omega\) (3.14) for any \(\tau\in M_\psi(H)\). In particular, if
  \(\omega\) is trivial on \(HZ(N)=HZ_N(G)\), then
  \((\operatorname{LI}^{G,\chi}_{H,\psi}(\tau))\cdot\omega\simeq
  \operatorname{LI}^{G,\chi}_{H,\psi}(\tau)\). Thus, for any
  \(\pi\in M_\chi(G)\), up to isomorphism \(\pi\cdot\omega\) depends
  only on the restriction of \(\omega\) to \(HZ(N)\)."
- Proof of Proposition 3.10, printed p. 1053 (PDF p. 13): "The first
  statement of part 5 is straightforward." "Relation (3.14) is
  straightforward and it implies the rest of part 6."

Correspondence and differences:

- The source's functor
  \(\operatorname{LI}^{G,\chi}_{H,\psi}\) is defined through a
  Lagrangian subgroup \(L\) and a character \(\theta\) of \(L\)
  extending \(\chi\psi\) on \(Z(N)\); here \(L\) and \(\theta\) are
  explicit arguments, and \(\psi\) and \(\chi\) are the restrictions of
  \(\theta\) to \(N\cap H\) and \(N\cap Z(G)\). Twisting replaces
  \(\theta\) by \(\theta\,\omega|_L\), whose restrictions are
  \(\psi\,\omega|_{H\cap N}\) (the source's \(\psi\omega|_H\)) and
  \(\chi\,\omega|_{Z_N(G)}\);
  conjugation replaces \(\theta\) by \(\theta^g\), whose restriction to
  \(N\cap Z(G)\) is \(\chi\).
- In part (6) the source's \(\omega\) is a character of the base group
  \(\underline G\), and \(\omega|_H\), \(\omega|_{Z_N(G)}\) and the
  twist \(\pi\cdot\omega\) are formed with its pullback
  \(\omega\circ p\) to \(G\). A character of \(G\) is such a pullback
  exactly when it is trivial on \(A=\ker p\); twisting by it leaves the
  restrictions of \(\theta\), \(\psi\) and \(\chi\) to \(A\)
  unchanged, so the twisted characters stay genuine and both sides of
  (3.14) stay in the genuine categories of the source. Here \(\omega\)
  is an arbitrary character of \(G\), and (3.14)
  (`lagrangianExtension_twist`, `lagrangianInductionTwistEquiv`) is
  proved in this generality, an algebraic generalization of the source
  statement; for \(\omega\) nontrivial on \(A\) the character
  \(\theta\,\omega|_L\) differs from \(\theta\) on \(A\) and need
  not be injective there. In `twistLagrangianInductionEquiv` and
  `twistEquivOfIsLocallyCharacter` the hypothesis `hωH` makes
  \(\omega\) trivial on \(A\le H\), so \(\omega\) is a pullback as in
  the source; in `twistEquivTwistOfEqOn` the characters \(\omega\),
  \(\omega'\) of \(G\) agree on \(A\), and the source's case is the
  one where both are pullbacks.
- In part (5) the Lagrangian subgroup is kept fixed, which requires
  \(L\) normal in \(G\); this holds whenever \(A\le L\), as recalled
  above. The conjugates are taken as \(x\mapsto\tau(g^{-1}xg)\) and
  \(y\mapsto\theta(g^{-1}yg)\); since \(g\) ranges over \(G\), the
  opposite convention gives the same family of isomorphisms (replace
  \(g\) by \(g^{-1}\)).
- The second statement of part (5) (the restrictions
  \(\operatorname{LR}^{G,\chi}_{H,\psi'}\pi\) form one \(G/NH\)-orbit)
  is not formalized here.
- The hypothesis of the second half of part (6), \(\omega\) trivial on
  \(HZ(N)\), is stated as \(\omega\) trivial on \(H\) and on \(Z(N)\),
  which is equivalent. The consequences for \(\pi\in M_\chi(G)\) are
  stated for representations that are locally-\(\chi\) on
  \(N\cap Z(G)\) (the condition of `lagrangianInductionRestrictionEquiv`),
  under the hypotheses on \(A\) listed above.
- The derivation of the second half of part (6) from (3.14) uses the
  independence of the character \(\theta\)
  (`lagrangianInductionEquivOfEqOn`) and the isomorphism
  \(\pi\cong\operatorname{LI}_\theta(\operatorname{LR}_\theta\pi)\) of
  part (1); the source leaves this step to the reader.
- The isomorphisms are constructed for each \(\tau\) or \(\pi\); their
  naturality is not formalized. The groups carry no topology and the
  representations no smoothness condition. Induction is coinduction;
  \(LH\) has finite index in \(G\).
