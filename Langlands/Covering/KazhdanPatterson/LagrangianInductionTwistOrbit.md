# Lagrangian inductions as an orbit of twists

This module formalizes, on objects, part (7) of Proposition 3.10 of
Kaplan, Lapid and Zou (see Sources): when \(G/H\) is abelian, the
Lagrangian inductions of a fixed representation \(\tau\) of \(H\), over
the admissible characters, are up to isomorphism the twists of one of
them by the characters of \(G/H\). All representations are complex
representations of groups without topology, on arbitrary complex
vector spaces.

Let \(G\) be a group and \(A\), \(H\), \(N\) subgroups of \(G\) forming
a special pair (`h : IsSpecialPair A H N`, module
`Langlands.Covering.KazhdanPatterson.SpecialPair`; \(G\) plays the role
of the source's covering group and \(A\) of the kernel of the
covering). Let \(L\) be a subgroup of \(G\) with \(L\le N\) (`hLN`)
that is Lagrangian in \(N\) (`hLag : IsLagrangian (L.subgroupOf N)`,
module `Langlands.Covering.KazhdanPatterson.HeisenbergLagrangian`: its
centralizer in \(N\) is \(L\)), let \(\theta\colon L\to\mathbb
C^\times\) be a character and \(\tau\) a representation of \(H\) on a
complex vector space \(V\) that is locally-\(\theta\) on \(L\cap H\)
(`hτ : LocallyCharacterCompatible L H θ τ`). Suppose that every
commutator \(gkg^{-1}k^{-1}\) of elements \(g,k\in G\) lies in \(H\)
(`hH`); as \(H\) is normal in \(G\) (`h.normal`), this says that
\(G/H\) is abelian. Then `lagrangianInduction_twist_orbit h hLN hLag θ
hH τ hτ` states both of the following.

- For every character \(\theta'\) of \(L\) that agrees with \(\theta\)
  on \(L\cap H\) there is a character \(\omega\colon G\to\mathbb
  C^\times\), trivial on \(H\), with
  \[
  \operatorname{Ind}_{LH}^{G}\tau[\theta']\cong
  \bigl(\operatorname{Ind}_{LH}^{G}\tau[\theta]\bigr)\,\omega .
  \]
- For every character \(\omega\colon G\to\mathbb C^\times\) trivial on
  \(H\) there is a character \(\theta'\) of \(L\) agreeing with
  \(\theta\) on \(L\cap H\), namely \(\theta'=\theta\,\omega|_L\), with
  \(\bigl(\operatorname{Ind}_{LH}^{G}\tau[\theta]\bigr)\,\omega\cong
  \operatorname{Ind}_{LH}^{G}\tau[\theta']\).

So the isomorphism classes of the Lagrangian inductions
\(\operatorname{Ind}_{LH}^G\tau[\theta']\), for the characters
\(\theta'\) of \(L\) agreeing with \(\theta\) on \(L\cap H\), are
exactly those of the twists of \(\operatorname{Ind}_{LH}^G\tau[\theta]\)
by the characters of \(G\) trivial on \(H\). Neither the irreducibility
of \(\tau\) nor any condition of \(\theta\) on \(A\) is assumed. The
declaration `lagrangianInductionEquivTwistOfEqOnInf` packages the first
statement as an explicit isomorphism with a chosen character
\(\omega\).

The Lagrangian extension \(\tau[\theta]\) (the unique representation of
\(LH\) that restricts to \(\tau\) on \(H\) and is locally-\(\theta\) on
\(L\)) and the Lagrangian induction
\(\operatorname{Ind}_{LH}^G\tau[\theta]\) are `lagrangianExtension` and
`lagrangianInduction` of the module
`Langlands.Covering.KazhdanPatterson.LagrangianInduction`; induction is
Mathlib's coinduction `Representation.coind`, and an isomorphism of
representations is Mathlib's `Representation.Equiv`. The twist
\(\rho\,\omega\colon x\mapsto\omega(x)\rho(x)\) is the Library's
`Langlands.twist` (module `Langlands.Representation.Twist.Definitions`).
`LocallyCharacterCompatible L H θ τ` (module
`Langlands.Covering.KazhdanPatterson.LocallyCharacterExtension`) says
that every vector is killed by a power of all the operators
\(\tau(z)-\theta(z)\), \(z\in L\cap H\), with an exponent common to all
\(z\). Here "\(\theta'\) agrees with \(\theta\) on \(L\cap H\)" is the
hypothesis `∀ z : L, (z : G) ∈ H → θ' z = θ z`, and "\(\omega\) is
trivial on \(H\)" is `∀ x ∈ H, ω x = 1`.

## Characters agreeing on the intersection with H

These results use neither `h`, `hLN` nor `hLag`.

- `mul_comp_subtype_eqOn_inf`: for a character \(\omega\) of \(G\)
  trivial on \(H\), the character \(\theta\,\omega|_L\) agrees with
  \(\theta\) on \(L\cap H\).
- `exists_eq_mul_comp_subtype_of_eqOn_inf` (`hH`): every character
  \(\theta'\) of \(L\) agreeing with \(\theta\) on \(L\cap H\) is
  \(\theta\,\omega|_L\) for a character \(\omega\) of \(G\) trivial on
  \(H\). The character \(\theta'\theta^{-1}\) of \(L\) is trivial on
  \(L\cap H\), and the Library's
  `CommutatorTwistModel.exists_extend_character` (module
  `Langlands.Representation.CommutatorTwistModel`) extends a character
  of a subgroup, with values in the units of an algebraically closed
  field and trivial on the intersection with a subgroup \(Z\)
  containing every commutator, to a character of \(G\) trivial on
  \(Z\). Applied with \(Z=H\), it gives \(\omega\) with
  \(\omega|_L=\theta'\theta^{-1}\).
- `twistCharacterOfEqOnInf θ hH hθ'`: such a character \(\omega\),
  chosen for \(\theta'\) with `hθ'` saying that \(\theta'\) agrees with
  \(\theta\) on \(L\cap H\); `twistCharacterOfEqOnInf_eq_one` says that
  it is trivial on \(H\), and `eq_mul_twistCharacterOfEqOnInf` that
  \(\theta'=\theta\,\omega|_L\).

## Twisting the Lagrangian induction

Here `h`, `hLN`, `hLag` and `hτ` are assumed.

- `twistLagrangianInductionEquivOfTrivialOn`: for a character \(\omega\)
  of \(G\) trivial on \(H\) (`hωH`),
  \((\operatorname{Ind}_{LH}^G\tau[\theta])\,\omega\cong
  \operatorname{Ind}_{LH}^G\tau[\theta\,\omega|_L]\). Relation (3.14),
  the Library's `lagrangianInductionTwistEquiv` (module
  `Langlands.Covering.KazhdanPatterson.LagrangianInductionSymmetries`),
  gives
  \(\operatorname{Ind}_{LH}^G(\tau\,\omega|_H)[\theta\,\omega|_L]\cong
  (\operatorname{Ind}_{LH}^G\tau[\theta])\,\omega\). Since
  \(\omega|_H=1\), \(\tau\,\omega|_H=\tau\) (the Library's `twist_one`,
  module `Langlands.Representation.Twist.AlgebraProof`); this equality,
  as the isomorphism `equivOfRepresentationEq` (module
  `Langlands.Representation.Category.Twist`), passes through the
  Lagrangian induction for \(\theta\,\omega|_L\) by the Library's
  `lagrangianInductionEquivOfEquiv` (module
  `Langlands.Covering.KazhdanPatterson.LagrangianCharacterIndependence`).
  The compatibility of \(\tau\) with \(\theta\,\omega|_L\) on
  \(L\cap H\) is `LocallyCharacterCompatible.congr` (module
  `Langlands.Covering.KazhdanPatterson.LocallyCharacterExtension`)
  applied to `mul_comp_subtype_eqOn_inf`.
- `lagrangianInductionEquivTwistOfEq`: if \(\theta'=\theta\,\omega|_L\)
  for a character \(\omega\) of \(G\) trivial on \(H\), then
  \(\operatorname{Ind}_{LH}^G\tau[\theta']\cong
  (\operatorname{Ind}_{LH}^G\tau[\theta])\,\omega\), the inverse of the
  previous isomorphism after substituting \(\theta'\).
- `lagrangianInductionEquivTwistOfEqOnInf` (`hH`, and \(\theta'\)
  agreeing with \(\theta\) on \(L\cap H\), `hθ'`):
  \(\operatorname{Ind}_{LH}^G\tau[\theta']\cong
  (\operatorname{Ind}_{LH}^G\tau[\theta])\,\omega\) for
  \(\omega=\) `twistCharacterOfEqOnInf θ hH hθ'`, by
  `lagrangianInductionEquivTwistOfEq`. The compatibility of \(\tau\)
  with \(\theta'\) on \(L\cap H\) is `hτ.congr hθ'`.
- `exists_lagrangianInduction_equiv_twist` (`hH`, `hθ'`): the same
  statement with \(\omega\) existentially quantified.
- `lagrangianInduction_twist_orbit` (`hH`): the two statements above;
  the first is `exists_lagrangianInduction_equiv_twist`, and the second
  takes \(\theta'=\theta\,\omega|_L\) (`mul_comp_subtype_eqOn_inf`) and
  `twistLagrangianInductionEquivOfTrivialOn`.

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Representation Theory 27 (2023),
1041–1087, [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659).

- Lemma 3.6 (2), printed p. 1048 (PDF p. 8): "PD(X) is the Pontryagin
  dual of X".
- §3.3, printed p. 1049 (PDF p. 9): \(G\) is an \(A\)-covering
  \(1\to A\to G\xrightarrow{p}\underline G\to1\) of the base group
  \(\underline G\) (underlined in the source), and a character of a
  subgroup is genuine if its restriction to \(A\) is faithful.
  Definition 3.8, same page: a special subgroup \(H\) is a finite
  index normal subgroup of \(G\).
- Proposition 3.10, printed p. 1051 (PDF p. 11): "Let \(\chi\) and
  \(\psi\) be consistent genuine characters of \(N\cap Z(G)=Z_N(G)\) and
  \(N\cap H\) and denote by \(\varphi\) their common restriction to
  \(Z_{N\cap H}(G)\)."
- Proposition 3.10 (7), printed p. 1052 (PDF p. 12): "Suppose that
  \(\Gamma=G/H\) is abelian. Then, for any \(\tau\in
  \operatorname{Irr}_\psi(H)\), the equivalence classes of
  \(\operatorname{LI}^{G,\chi'}_{H,\psi}(\tau)\), where \(\chi'\) ranges
  over the characters of \(Z_N(G)\) that extend \(\varphi\) (i.e., are
  consistent with \(\psi\)), form a \(\operatorname{PD}(\Gamma)\)-orbit
  in \(\operatorname{Irr}_\varphi(G)\) under twisting."
- Proof of Proposition 3.10, printed p. 1052 (PDF p. 12): "The functor
  \(\operatorname{LI}^{G,\chi}_{H,\psi}\) is defined using a choice of a
  Lagrangian subgroup \(L\) of \(N\) and a character \(\theta\) of \(L\)
  that extends the character \(\chi\psi\) of
  \(Z(N)=(N\cap Z(G))(N\cap H)\)", and
  \(\operatorname{LI}^{G,\chi}_{H,\psi}\tau=
  \operatorname{Ind}^G_{LH}\tau[\theta]\).
- Proof of Proposition 3.10, printed p. 1053 (PDF p. 13): "Part 7
  follows from part 6 and the fact that every character of
  \(Z_N(G)/Z_{N\cap H}(G)\) can be extended to a character of
  \(\Gamma\) (since \(\Gamma\) is abelian by assumption)."

Correspondence and differences:

- The source indexes the family by the characters \(\chi'\) of
  \(Z_N(G)\) extending \(\varphi\), and
  \(\operatorname{LI}^{G,\chi'}_{H,\psi}\tau\) is
  \(\operatorname{Ind}_{LH}^G\tau[\theta']\) for a character
  \(\theta'\) of \(L\) extending \(\chi'\psi\) on \(Z(N)\). Here the
  family is indexed directly by the characters \(\theta'\) of \(L\) that
  agree with \(\theta\) on \(L\cap H\). For a special pair and a
  Lagrangian \(L\le N\), \(L\cap H=N\cap H\)
  (`IsSpecialPair.inf_eq_of_isLagrangian`, module
  `Langlands.Covering.KazhdanPatterson.LagrangianInduction`), on which
  the source's \(\theta\) restricts to \(\psi\); so these \(\theta'\) are
  the characters of \(L\) extending \(\psi\). In the source, where
  \(Z(N)=Z_N(G)(N\cap H)\), such a \(\theta'\) extends \(\chi'\psi\) for
  its restriction \(\chi'\) to \(Z_N(G)\), and every \(\chi'\)
  extending \(\varphi\) arises in this way because \(L\) is commutative.
  This translation between the two indexings is not formalized here.
- The hypothesis that \(\Gamma=G/H\) is abelian is `hH`: every
  commutator of \(G\) lies in \(H\).
- The source twists by \(\operatorname{PD}(\Gamma)\), the Pontryagin
  dual of \(\Gamma\), through the projection \(G\to\Gamma\). Here
  \(\omega\) ranges over all characters \(G\to\mathbb C^\times\)
  trivial on \(H\), that is, the characters of \(G/H\); the groups carry
  no topology. As \(H\) has finite index in \(G\) (the field
  `finiteIndex` of `IsSpecialPair`, as in Definition 3.8), \(G/H\) is
  finite and these characters take values in roots of unity. Such an
  \(\omega\) is trivial on \(A\le H\) (`IsSpecialPair.le_left`).
- The source takes \(\tau\) irreducible and \(\chi\), \(\psi\) genuine,
  and states that the classes form an orbit in
  \(\operatorname{Irr}_\varphi(G)\). Here \(\tau\) is any representation
  locally-\(\theta\) on \(L\cap H\), \(\theta\) is any character of
  \(L\) (no injectivity on \(A\) is assumed), and the statement is the
  equality of the two families of isomorphism classes; irreducibility
  of the Lagrangian inductions is not part of it. This is an algebraic
  generalization of the source statement.
- The proof differs from the source's: instead of extending a
  character of \(Z_N(G)/Z_{N\cap H}(G)\) to \(\Gamma\), it extends the
  character \(\theta'\theta^{-1}\) of \(L\), trivial on \(L\cap H\), to
  a character of \(G\) trivial on \(H\), and then applies relation
  (3.14) of part (6). This route is derived here; the source states
  only the one-sentence proof quoted above.
- The isomorphisms are constructed for each \(\tau\); their naturality
  is not formalized. Induction is coinduction; \(LH\) has finite index
  in \(G\).
