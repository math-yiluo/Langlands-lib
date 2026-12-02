# Conjugation orbits of Lagrangian restrictions and the orbit correspondence

This module formalizes, on objects, the second statement of part (5)
and part (8) of Proposition 3.10 of Kaplan, Lapid and Zou (see
Sources). Part (5): the Lagrangian restrictions of a representation of
\(G\), over the admissible characters, are up to isomorphism the
conjugates of one of them by the elements of \(G\). Part (8): Lagrangian
induction matches conjugation orbits of representations of \(H\) with
orbits of representations of \(G\) under twisting by the characters of
\(G/H\). All representations are complex representations of groups
without topology, on arbitrary complex vector spaces.

Throughout, \(G\) is a group and \(A\), \(H\), \(N\) are subgroups of
\(G\) forming a special pair (`h : IsSpecialPair A H N`, module
`Langlands.Covering.KazhdanPatterson.SpecialPair`; \(G\) plays the role
of the source's covering group and \(A\) of the kernel of the
covering). \(L\) is a subgroup of \(G\) with \(L\le N\) (`hLN`) that is
Lagrangian in \(N\) (`hLag : IsLagrangian (L.subgroupOf N)`, module
`Langlands.Covering.KazhdanPatterson.HeisenbergLagrangian`: its
centralizer in \(N\) is \(L\)), and \(L\) and \(H\) are normal in \(G\)
(instance arguments `[L.Normal] [H.Normal]`). The main results are the
following; each result below lists the further hypotheses it uses.

- `lagrangianRestriction_conj_orbit` (part (5)): let
  \(\theta\colon L\to\mathbb C^\times\) be a character, \(A\le L\)
  (`hAL`) with \(A\) central in \(G\) (`hAc : A ≤ center G`), and
  \(\theta\) injective on \(A\) (`hθ`). For every representation
  \(\pi\) of \(G\), the isomorphism classes of the Lagrangian
  restrictions \(\pi^{(\theta')}|_H\), for the characters \(\theta'\) of
  \(L\) that agree with \(\theta\) on \(L\cap Z(G)\), are exactly those
  of the conjugates \(x\mapsto\pi^{(\theta)}|_H(g^{-1}xg)\), \(g\in G\).
  Conjugation by an element of \(NH\) does not change the isomorphism
  class of a representation of \(H\)
  (`IsSpecialPair.nonempty_conj_equiv_of_mem_sup`).
- `lagrangianInduction_twist_equiv_iff_conj` (part (8)): let \(A\le L\)
  (`hAL`) with \(A\) central (`hAc`), finite and cyclic
  (`[IsCyclic A] [Finite A]`), suppose that every commutator
  \(gkg^{-1}k^{-1}\) of \(G\) lies in \(H\) (`hH`, i.e. \(G/H\) is
  abelian), let \(\theta_1,\theta_2\colon L\to\mathbb C^\times\) be
  characters injective on \(A\) (`hθ₁`, `hθ₂`), \(\tau_1\) a
  representation of \(H\) on \(V\) that is locally-\(\theta_1\) on
  \(L\cap H\) (`hτ₁`) and \(\tau_2\) a representation of \(H\) on a
  nonzero space \(W\) (`[Nontrivial W]`) that is locally-\(\theta_2\)
  on \(L\cap H\) (`hτ₂`). Then
  \(\operatorname{Ind}_{LH}^G\tau_2[\theta_2]\cong
  (\operatorname{Ind}_{LH}^G\tau_1[\theta_1])\,\omega\) for some
  character \(\omega\colon G\to\mathbb C^\times\) trivial on \(H\)
  exactly when \(\tau_2\) is isomorphic to a conjugate
  \(x\mapsto\tau_1(g^{-1}xg)\) for some \(g\in G\).

The Lagrangian extension \(\tau[\theta]\), the Lagrangian induction
\(\operatorname{Ind}_{LH}^G\tau[\theta]\) and the Lagrangian restriction
\(\pi^{(\theta)}|_H\) (the \(\theta\)-part of \(\pi\) along \(L\), as a
representation of \(H\)) are `lagrangianExtension`,
`lagrangianInduction` and `lagrangianRestriction` of the module
`Langlands.Covering.KazhdanPatterson.LagrangianInduction`; induction is
Mathlib's coinduction `Representation.coind`, and an isomorphism of
representations is Mathlib's `Representation.Equiv`. The twist
\(\rho\,\omega\colon x\mapsto\omega(x)\rho(x)\) is the Library's
`Langlands.twist` (module `Langlands.Representation.Twist.Definitions`).
`IsLocallyCharacter π j χ` and `LocallyCharacterCompatible L H θ τ`
(module `Langlands.Covering.KazhdanPatterson.LocallyCharacterExtension`)
say that every vector is killed by a power of all the operators
\(\pi(j(y))-\chi(y)\), respectively \(\tau(z)-\theta(z)\) for
\(z\in L\cap H\), with an exponent common to all \(y\) or \(z\).
This page writes conjugates with the source's convention (§2, printed
pp. 1043–1044): \(\tau^g(x)=\tau(gxg^{-1})\) for a representation or
character \(\tau\). `conjCharacter θ g` (module
`Langlands.Covering.KazhdanPatterson.HeisenbergLagrangian`) is
\(\theta^g\colon y\mapsto\theta(gyg^{-1})\), so
\(\theta^{g^{-1}}\colon y\mapsto\theta(g^{-1}yg)\) is
`conjCharacter θ g⁻¹`. The conjugates in the Lean statements are
\(\tau^{g^{-1}}\colon x\mapsto\tau(g^{-1}xg)\), written
`τ.comp (MulAut.conjNormal g⁻¹).toMonoidHom`. "\(\theta'\)
agrees with \(\theta\) on \(L\cap Z(G)\)" is
`∀ n : L, (n : G) ∈ center G → θ' n = θ n`, and "\(\omega\) is trivial
on \(H\)" is `∀ x ∈ H, ω x = 1`.

## Conjugating Lagrangian restrictions (part (5))

- `lagrangianRestrictionConjugateEquiv` (`h`, `hLN`, `hLag`, \(L\), \(H\)
  normal): for \(g\in G\), a character \(\theta'\) of \(L\) with
  \(\theta'=\theta^{g^{-1}}\) (`hθ' : conjCharacter θ g⁻¹ = θ'`) and a
  representation \(\pi\) of \(G\), the operator \(\pi(g^{-1})\) is an
  isomorphism from \(\pi^{(\theta')}|_H\) to the conjugate
  \((\pi^{(\theta)}|_H)^{g^{-1}}\colon
  x\mapsto\pi^{(\theta)}|_H(g^{-1}xg)\). The linear isomorphism is the
  inverse of the Library's `characterPartConjEquiv` (module
  `Langlands.Covering.KazhdanPatterson.LagrangianCharacterIndependence`),
  which is \(\pi(g)\) from the \(\theta\)-part onto the
  \(\theta'\)-part; it intertwines because
  \(\pi(g^{-1})\pi(x)=\pi(g^{-1}xg)\pi(g^{-1})\).
- `IsSpecialPair.nonempty_conj_equiv_of_mem_sup` (`h`, \(H\) normal):
  for \(g\in NH\) (`hg : g ∈ N ⊔ H`) and a representation \(\tau\) of
  \(H\), the conjugate \(x\mapsto\tau(g^{-1}xg)\) is isomorphic to
  \(\tau\). Write \(g=nk\) with \(n\in N\), \(k\in H\) (Mathlib's
  `Subgroup.mem_sup_of_normal_right`); \(n\) commutes with \(H\)
  (`IsSpecialPair.le_centralizer`), so the conjugate is
  \(x\mapsto\tau(k^{-1}xk)\), and the Library's `innerPullbackEquiv`
  (module `Langlands.Representation.Induction.InnerLeviTransport`), the
  operator \(\tau(k)\), is an isomorphism from it to \(\tau\).
- `exists_lagrangianRestriction_equiv_conj` (also `hAL`, `hθ`, `hAc`):
  for a character \(\theta'\) of \(L\) agreeing with \(\theta\) on
  \(L\cap Z(G)\), \(\pi^{(\theta')}|_H\) is isomorphic to a conjugate of
  \(\pi^{(\theta)}|_H\). The Library's
  `IsSpecialPair.exists_conjCharacter_eq_iff` (module
  `Langlands.Covering.KazhdanPatterson.SpecialPairDuality`), Lemma 3.9
  (6) for the subgroup \(L\), gives \(g\in G\) with
  \(\theta'=\theta^{g}\) (`conjCharacter θ g = θ'`); then
  `lagrangianRestrictionConjugateEquiv` applies to \(g^{-1}\).
- `lagrangianRestriction_conj_orbit` (same hypotheses): both
  directions. The first is `exists_lagrangianRestriction_equiv_conj`;
  for the second, \(\theta^{g^{-1}}\) agrees with \(\theta\) on
  \(L\cap Z(G)\)
  (`IsSpecialPair.exists_conjCharacter_eq_iff` again), and the inverse
  of `lagrangianRestrictionConjugateEquiv` is the isomorphism.

## Local characters

Here \(K\), \(Y\) are groups, \(j\colon Y\to K\) a homomorphism and
\(V\), \(W\) complex vector spaces.

- `IsLocallyCharacter.of_equiv`: if \(\pi\) is locally-\(\chi\) along
  \(j\), so is every representation isomorphic to \(\pi\). By the
  Library's `isLocallyCharacter_iff_characterPart_eq_top` (module
  `Langlands.Covering.KazhdanPatterson.LocallyCharacterInduction`) the
  condition says that the \(\chi\)-part is everything, and the Library's
  `map_characterPart_eq` (module
  `Langlands.Covering.KazhdanPatterson.WellMatchedTransferProperties`)
  says that an isomorphism maps the \(\chi\)-part onto the
  \(\chi\)-part.
- `IsLocallyCharacter.eq`: if \(V\ne0\) and \(\pi\) is locally-\(\chi\)
  and locally-\(\chi'\) along \(j\), then \(\chi=\chi'\): otherwise the
  two parts, both equal to \(V\), would meet only in \(0\) (the
  Library's `disjoint_characterPart`, same module as
  `isLocallyCharacter_iff_characterPart_eq_top`).
- `nontrivial_of_submodule_linearEquiv`: if a submodule of \(X\) is
  linearly isomorphic to a nonzero space, then \(X\ne0\).
- `IsSpecialPair.locallyCharacterCompatible_of_equiv` and
  `IsSpecialPair.eqOn_inf_of_locallyCharacterCompatible` (`h`, `hLN`,
  `hLag`): the same two statements for local \(\theta\)-ness on
  \(L\cap H\); for the second, a representation of \(H\) on a nonzero
  space that is locally-\(\theta\) and locally-\(\theta'\) on
  \(L\cap H\) has \(\theta=\theta'\) on \(L\cap H\). Both pass through
  the Library's `IsSpecialPair.locallyCharacterCompatible_iff` (module
  `Langlands.Covering.KazhdanPatterson.LagrangianInduction`), which
  rewrites local \(\theta\)-ness on \(L\cap H\) as local-character-ness
  along the inclusion \(H\cap N\to H\).

## The orbit correspondence (part (8))

Here `h`, `hLN`, `hLag`, \(L\), \(H\) normal, `hτ₁`, `hτ₂` and
`[Nontrivial W]` are assumed.

- `exists_lagrangianInduction_equiv_twist_of_equiv_conj` (`hH`): if
  \(\tau_2\cong(x\mapsto\tau_1(g^{-1}xg))\) for some \(g\in G\), then
  \(\operatorname{Ind}_{LH}^G\tau_2[\theta_2]\cong
  (\operatorname{Ind}_{LH}^G\tau_1[\theta_1])\,\omega\) for a character
  \(\omega\) of \(G\) trivial on \(H\). The conjugate of \(\tau_1\) is
  locally-\(\theta_1^{g^{-1}}\) on \(L\cap H\) (the Library's
  `LocallyCharacterCompatible.conj`, module
  `Langlands.Covering.KazhdanPatterson.LagrangianInductionSymmetries`),
  hence so is \(\tau_2\), and therefore \(\theta_2=\theta_1^{g^{-1}}\) on
  \(L\cap H\) (`IsSpecialPair.eqOn_inf_of_locallyCharacterCompatible`).
  The isomorphism is the composite of
  \(\operatorname{Ind}\tau_2[\theta_2]\cong
  \operatorname{Ind}\tau_1^{g^{-1}}[\theta_2]\) (the Library's
  `lagrangianInductionEquivOfEquiv`, module
  `Langlands.Covering.KazhdanPatterson.LagrangianCharacterIndependence`),
  \(\operatorname{Ind}\tau_1^{g^{-1}}[\theta_2]\cong
  (\operatorname{Ind}\tau_1^{g^{-1}}[\theta_1^{g^{-1}}])\,\omega\) for
  \(\omega=\) `twistCharacterOfEqOnInf` (part (7),
  `lagrangianInductionEquivTwistOfEqOnInf`, module
  `Langlands.Covering.KazhdanPatterson.LagrangianInductionTwistOrbit`),
  and the twist by \(\omega\) (the Library's `twistEquiv`) of
  \(\operatorname{Ind}\tau_1^{g^{-1}}[\theta_1^{g^{-1}}]\cong
  \operatorname{Ind}\tau_1[\theta_1]\) (the first statement of part
  (5) at \(g^{-1}\), the Library's `lagrangianInductionConjEquiv`). The genuineness
  hypotheses are not used here.
- `exists_equiv_conj_of_lagrangianInduction_equiv_twist` (`hAL`, `hAc`,
  `[IsCyclic A] [Finite A]`, `hθ₁`, `hθ₂`; not `hH`): if
  \(E\colon\operatorname{Ind}_{LH}^G\tau_2[\theta_2]\cong
  (\operatorname{Ind}_{LH}^G\tau_1[\theta_1])\,\omega\) with \(\omega\)
  trivial on \(H\) (`hωH`), then \(\tau_2\) is isomorphic to a conjugate
  of \(\tau_1\). Put \(\theta_3=\theta_1\,\omega|_L\), which is
  injective on \(A\) since \(\omega\) is trivial on \(A\le H\)
  (`IsSpecialPair.le_left`). By `twistLagrangianInductionEquivOfTrivialOn`
  (relation (3.14) for \(\omega\) trivial on \(H\), module
  `Langlands.Covering.KazhdanPatterson.LagrangianInductionTwistOrbit`),
  \(E\) gives \(F\colon\operatorname{Ind}\tau_2[\theta_2]\cong
  \pi:=\operatorname{Ind}\tau_1[\theta_3]\). The Library's
  `isLocallyCharacter_lagrangianInduction` (part (1), module
  `Langlands.Covering.KazhdanPatterson.LagrangianInduction`) makes
  \(\operatorname{Ind}\tau_2[\theta_2]\) locally-\(\theta_2\) and, through
  \(F\), locally-\(\theta_3\) on \(N\cap Z(G)\); it is nonzero, since
  the Library's `lagrangianRestrictionInductionEquiv` (part (1)) makes
  its Lagrangian restriction isomorphic to \(\tau_2\). So
  \(\theta_2=\theta_3\) on \(L\cap Z(G)\) (`IsLocallyCharacter.eq`), and
  `exists_lagrangianRestriction_equiv_conj` gives \(g\in G\) with
  \(\pi^{(\theta_2)}|_H\cong(x\mapsto\pi^{(\theta_3)}|_H(g^{-1}xg))\).
  Then \(\tau_2\cong\operatorname{LR}_{\theta_2}
  \operatorname{Ind}\tau_2[\theta_2]\cong\pi^{(\theta_2)}|_H\) (the
  Library's `lagrangianRestrictionInductionEquiv` and
  `lagrangianRestrictionEquivOfEquiv`, module
  `Langlands.Covering.KazhdanPatterson.WellMatchedTransferProperties`),
  and \(\pi^{(\theta_3)}|_H\cong\tau_1\) (again
  `lagrangianRestrictionInductionEquiv`), conjugated by \(g\) with the
  Library's `equivCompOfEq` (module
  `Langlands.Covering.KazhdanPatterson.LagrangianInduction`).
- `lagrangianInduction_twist_equiv_iff_conj` (all of the above): the
  two previous results as an equivalence.

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Representation Theory 27 (2023),
1041–1087, [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659).

- §2, printed p. 1043 (PDF p. 3): \(x^y=y^{-1}xy\) is the conjugation
  of \(x\) by \(y\), and \({}^yx=yxy^{-1}\).
- §2, printed p. 1044 (PDF p. 4): "For an element \(x\in G\), we
  denote by \(\pi^x\) the representation on \(V\) given by
  \(\pi^x(g)=\pi({}^xg)\)", that is, \(\pi^x(g)=\pi(xgx^{-1})\).
- §3.3, printed p. 1049 (PDF p. 9): \(G\) is an \(A\)-covering
  \(1\to A\to G\xrightarrow{p}\underline G\to1\) with \(A\) central and
  finite cyclic, and a character of a subgroup is genuine if its
  restriction to \(A\) is faithful.
- Lemma 3.9 (6), printed p. 1050 (PDF p. 10): for \(N'\le N\)
  containing \(A\) and a genuine character \(\chi\) of \(N'\) with
  restriction \(\psi\) to \(Z_{N'}(G)\), "the \(G\)-orbit of \(\chi\)
  consists of the characters of \(N'\) that extend \(\psi\)".
- Proposition 3.10, printed p. 1051 (PDF p. 11): "Let \(\chi\) and
  \(\psi\) be consistent genuine characters of \(N\cap Z(G)=Z_N(G)\) and
  \(N\cap H\) and denote by \(\varphi\) their common restriction to
  \(Z_{N\cap H}(G)\)." "(5) \(\operatorname{LI}^{G,\chi}_{H,\psi^g}(\tau^g)
  \simeq\operatorname{LI}^{G,\chi}_{H,\psi}\tau\) for any
  \(\tau\in M_\psi(H)\) and \(g\in G\). Thus, for any
  \(\pi\in\operatorname{Irr}_\chi(G)\), the equivalence classes of
  \(\operatorname{LR}^{G,\chi}_{H,\psi'}(\pi)\), where \(\psi'\) ranges
  over the characters of \(N\cap H\) that extend \(\varphi\) (i.e., are
  consistent with \(\chi\)), form a \(G/NH\)-orbit in
  \(\operatorname{Irr}_\varphi(H)\) under conjugation."
- Proposition 3.10 (8), printed p. 1052 (PDF p. 12): "Suppose that
  \(\Gamma\) is abelian. Then, we have a natural bijection between the
  \(\Gamma\)-orbits in \(\operatorname{Irr}_\varphi(H)\) under
  conjugation and the \(\operatorname{PD}(\Gamma)\)-orbits in
  \(\operatorname{Irr}_\varphi(G)\) under twisting." Here
  \(\Gamma=G/H\) (part (7)) and \(\operatorname{PD}\) is the Pontryagin
  dual (Lemma 3.6 (2), printed p. 1048, PDF p. 8).
- Proof of Proposition 3.10, printed p. 1052 (PDF p. 12): the functor
  \(\operatorname{LI}^{G,\chi}_{H,\psi}\) is defined by a Lagrangian
  subgroup \(L\) of \(N\) and a character \(\theta\) of \(L\) extending
  \(\chi\psi\) on \(Z(N)\), as \(\operatorname{Ind}_{LH}^G\tau[\theta]\).
- Proof of Proposition 3.10, printed p. 1053 (PDF p. 13): "Part 3 is
  similar: an inverse \(\operatorname{LR}^{G,\chi}_{H,N}\) is given by
  \(\operatorname{Res}^{LH}_H(\operatorname{Res}^G_{LH}\pi)^{(\theta)}\)."
  "The first statement of part 5 is straightforward. The other
  statement follows from Lemma 3.9 part 6." "Part 8 follows from parts
  5 and 7."

Correspondence and differences:

- Indexing. The source indexes the Lagrangian restrictions in part (5)
  by the characters \(\psi'\) of \(N\cap H\) consistent with \(\chi\),
  each through a character of \(L\) extending \(\chi\psi'\) on
  \(Z(N)\). Here they are indexed by the characters \(\theta'\) of
  \(L\) that agree with \(\theta\) on \(L\cap Z(G)\), which equals
  \(N\cap Z(G)\) (the Library's `inf_center_eq_of_isLagrangian`, module
  `Langlands.Covering.KazhdanPatterson.LagrangianInduction`); the
  translation between the two indexings is not formalized here. In part
  (8) the characters \(\theta_1\), \(\theta_2\) are explicit, where the
  source determines \(\psi'\) from \(\tau\in\operatorname{Irr}_\varphi(H)\)
  and lets \(\chi'\) vary.
- Orbits. The source's \(G/NH\)-orbit in part (5) is stated here as the
  set of conjugates by all \(g\in G\), together with
  `IsSpecialPair.nonempty_conj_equiv_of_mem_sup`: conjugation by
  elements of \(NH\) does not change isomorphism classes. The
  conjugate in the Lean statements is \(x\mapsto\tau(g^{-1}xg)\),
  which is the source's \(\tau^{g^{-1}}\) (§2, printed p. 1044:
  \(\tau^g(x)=\tau(gxg^{-1})\)), and the character
  \(y\mapsto\theta(g^{-1}yg)\) (`conjCharacter θ g⁻¹`) is the
  source's \(\theta^{g^{-1}}\). Since \(g\mapsto g^{-1}\) is a
  bijection of \(G\) (and of \(G/NH\) and \(G/H\)), the set of these
  conjugates over all \(g\in G\) is the source's orbit
  \(\{\tau^g: g\in G\}\). In part (8) the source's
  \(\Gamma\)-orbits are formed with the same conjugation, and its
  \(\operatorname{PD}(\Gamma)\) is replaced by the characters of \(G\)
  trivial on \(H\), the characters of the finite group \(G/H\) (`h`
  includes that \(H\) has finite index).
- The bijection of part (8). The module proves that the map induced by
  \(\tau\mapsto\operatorname{Ind}_{LH}^G\tau[\theta]\) on orbits is well
  defined and injective, in the form of the equivalence
  `lagrangianInduction_twist_equiv_iff_conj`. It does not restate
  surjectivity; for a representation \(\pi\) of \(G\) that is
  locally-\(\chi\) on \(N\cap Z(G)\), \(\chi\) the restriction of a
  character \(\theta\) as above, the Library's
  `lagrangianInductionRestrictionEquiv` (part (1)) gives
  \(\pi\cong\operatorname{Ind}_{LH}^G\tau[\theta]\) with
  \(\tau=\pi^{(\theta)}|_H\).
- Generality. The source works with irreducible representations and
  genuine characters. Here \(\pi\), \(\tau_1\), \(\tau_2\) are arbitrary
  representations satisfying the stated local-character conditions,
  with \(\tau_2\) on a nonzero space; the hypotheses `hθ`, `hθ₁`, `hθ₂`
  (injectivity on \(A\)) are genuineness in the sense of §3.3, and
  `hAc` with `[IsCyclic A] [Finite A]` is the source's standing
  assumption on the kernel. The well-definedness direction of part (8)
  uses neither genuineness nor the hypotheses on \(A\), and injectivity
  does not use that \(G/H\) is abelian; these are algebraic
  generalizations of the source statements.
- Proofs. The source proves the second statement of part (5) by citing
  Lemma 3.9 (6), and part (8) by citing parts (5) and (7); the steps
  written out above (the identification of the characters through the
  uniqueness of local characters on nonzero spaces, and the passage
  through the Lagrangian restriction) are derived here.
- The isomorphisms are constructed for each representation; naturality
  is not formalized. The groups carry no topology and the
  representations no smoothness condition. Induction is coinduction;
  \(LH\) has finite index in \(G\).
