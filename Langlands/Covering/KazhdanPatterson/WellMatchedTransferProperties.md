# Properties of the transfer between well-matched special pairs

This module proves, on objects, consequences of parts (1) and (3) of
Proposition 3.10 of Kaplan, Lapid and Zou (see Sources) for the
Lagrangian restriction and for the transfer (3.20) of their
Proposition 3.19: both carry isomorphic representations to isomorphic
ones, and neither depends, up to isomorphism, on the Lagrangian
subgroups and on the characters with given restrictions to the centers.
It also proves the compatibility of the transfer with twisting stated
in Proposition 3.19, in an algebraic generalization (twisting
characters of the covering groups instead of a character of the base
group; see the correspondence below). All representations are complex
representations of groups without topology, on arbitrary complex vector
spaces.

The Lagrangian restriction, for a group \(G\), subgroups \(A\), \(H\),
\(N\) forming a special pair (`h : IsSpecialPair A H N`, module
`Langlands.Covering.KazhdanPatterson.SpecialPair`; \(G\) plays the role
of the source's \(A\)-covering and \(A\) of its kernel), a subgroup
\(L\le N\) (`hLN`) that is Lagrangian in \(N\)
(`hLag : IsLagrangian (L.subgroupOf N)`: its centralizer in \(N\) is
\(L\)) and a character \(\theta\colon L\to\mathbb C^\times\), is
\(\operatorname{LR}_\theta\pi=\pi^{(\theta)}|_H\)
(`lagrangianRestriction`, module
`Langlands.Covering.KazhdanPatterson.LagrangianInduction`): the action
of \(H\) on the \(\theta\)-part of \(\pi\) along \(L\). The
\(\chi\)-part `characterPart π j χ` (module
`Langlands.Covering.KazhdanPatterson.LocallyCharacterInduction`), for a
homomorphism \(j\colon Y\to K\), a character \(\chi\) of \(Y\) and a
representation \(\pi\) of \(K\), consists of the vectors killed by a
common power of all the operators \(\pi(j(y))-\chi(y)\), \(y\in Y\).
The twist \(\pi\,\omega\) of \(\pi\) by a character \(\omega\) is
`Langlands.twist ω π`, \(g\mapsto\omega(g)\pi(g)\) on the same space
(module `Langlands.Representation.Twist.Definitions`).

The transfer, for two such data \((G_i,A_i,H_i,N_i,L_i,\theta_i)\)
(`h₁`, `h₂`, `hL₁`, `hLag₁`, `θ₁`, `hL₂`, `hLag₂`, `θ₂`) and a group
isomorphism \(\iota\colon H_1\to H_2\) (`ι : H₁ ≃* H₂`) with

- `hιN`: \(x\in N_1\) if and only if \(\iota(x)\in N_2\), for
  \(x\in H_1\);
- `hθι`: \(\theta_2(\iota(x))=\theta_1(x)\) for every \(x\in H_1\) with
  \(x\in L_1\) and \(\iota(x)\in L_2\),

is
\(T\pi=\operatorname{LI}_{\theta_2}(\operatorname{LR}_{\theta_1}\pi\circ\iota^{-1})\)
(`wellMatchedTransfer`, module
`Langlands.Covering.KazhdanPatterson.WellMatchedTransfer`).

The results and the hypotheses each one uses:

- `map_characterPart_eq`, `characterPartEquivOfEquiv`: an isomorphism
  \(e\colon\pi\cong\pi'\) of representations of \(K\) maps the
  \(\chi\)-part of \(\pi\) onto that of \(\pi'\), and so gives a linear
  isomorphism between them.
- `characterPart_twist`: for a character \(\omega\) of \(K\), the
  \((\chi\cdot\omega\circ j)\)-part of \(\pi\,\omega\) is the
  \(\chi\)-part of \(\pi\).
- `lagrangianRestrictionEquivOfEquiv` (`h`, `hLN`, `hLag`):
  \(\pi\cong\pi'\) implies
  \(\operatorname{LR}_\theta\pi\cong\operatorname{LR}_\theta\pi'\).
- `lagrangianRestrictionTwistEquiv` (`h`, `hLN`, `hLag`): for every
  character \(\omega\colon G\to\mathbb C^\times\) and every \(\pi\),
  \[
  \operatorname{LR}_{\theta\,\omega|_L}(\pi\,\omega)\cong
  (\operatorname{LR}_\theta\pi)\,\omega|_H .
  \]
- `lagrangianRestrictionEquivOfIsLagrangian`: let \(L'\le N\) (`hL'N`)
  be another subgroup Lagrangian in \(N\) (`hLag'`) and \(\theta'\) a
  character of \(L'\). Assume that \(A\) is central
  (`hAc : A ≤ center G`), finite and cyclic (`[IsCyclic A] [Finite A]`),
  that \(A\le L\) (`hAL`), that \(\theta\) is injective on \(A\)
  (`hθ`), and that \(\theta'(x)=\theta(x)\) for every
  \(x\in L\cap L'\) centralizing \(N\) (`hθθ'`). Then
  \(\operatorname{LR}_\theta\pi\cong\operatorname{LR}_{\theta'}\pi\) for
  every \(\pi\) that is locally-\(\chi\) on \(N\cap Z(G)\) for the
  restriction \(\chi\) of \(\theta\) (`hπ`).
- `wellMatchedTransferEquivOfEquiv` (the data of the transfer):
  \(\pi\cong\pi'\) implies \(T\pi\cong T\pi'\).
- `wellMatchedTransferEquivOfIsLagrangian`: let \(L_i'\le N_i\)
  (`hL₁'`, `hL₂'`) be other subgroups Lagrangian in \(N_i\) (`hLag₁'`,
  `hLag₂'`) and \(\theta_i'\) characters of \(L_i'\) satisfying the
  hypothesis `hθι` (`hθι'`), so that the transfer \(T'\) along
  \((L_1',\theta_1',L_2',\theta_2')\) is defined. Assume that
  \(\theta_i'(x)=\theta_i(x)\) for every \(x\in L_i\cap L_i'\)
  centralizing \(N_i\) (`hθθ₁`, `hθθ₂`), that \(A_i\le L_i\) (`hAL₁`,
  `hAL₂`), that \(\theta_i\) is injective on \(A_i\) (`hθ₁`, `hθ₂`), and
  that \(A_i\) is central (`hAc₁`, `hAc₂`), finite and cyclic
  (`[IsCyclic A₁] [Finite A₁]`, and the same for \(A_2\)). Then
  \(T'\pi\cong T\pi\) for every representation \(\pi\) of \(G_1\) that
  is locally-\(\chi_1\) on \(N_1\cap Z(G_1)\) for the restriction
  \(\chi_1\) of \(\theta_1\) (`hπ`).
- `twist_congruous` (`hθι`, `hω`): for characters \(\omega_1\),
  \(\omega_2\) of \(G_1\), \(G_2\) with
  \(\omega_2(\iota(x))=\omega_1(x)\) for \(x\in H_1\) (`hω`), the
  characters \(\theta_i\,\omega_i|_{L_i}\) satisfy the hypothesis `hθι`,
  so the transfer \(T^\omega\) along
  \((L_1,\theta_1\,\omega_1|_{L_1},L_2,\theta_2\,\omega_2|_{L_2})\) is
  defined.
- `twist_transferRestriction` (`hω`): the representation
  \((\operatorname{LR}_{\theta_1}\pi\circ\iota^{-1})\,\omega_2|_{H_2}\)
  equals
  \(((\operatorname{LR}_{\theta_1}\pi)\,\omega_1|_{H_1})\circ\iota^{-1}\).
- `wellMatchedTransferTwistEquiv` (`hω`; `hAL₂`, `hθ₂`, `hAc₂`,
  `[IsCyclic A₂]`, `[Finite A₂]`; and `hωA₂`: \(\omega_2\) is trivial
  on \(A_2\)): for every representation \(\pi\) of \(G_1\),
  \[
  T^\omega(\pi\,\omega_1)\cong(T\pi)\,\omega_2 .
  \]

`IsLocallyCharacter π (N ⊓ center G).subtype χ` says that every vector
is killed by a power of all the operators \(\pi(z)-\chi(z)\),
\(z\in N\cap Z(G)\), with an exponent common to all \(z\). Since
\(L,L'\le N\) and both contain the center \(Z(N)\) of \(N\)
(`mem_of_mem_center_of_isLagrangian`, module
`Langlands.Covering.KazhdanPatterson.LagrangianInduction`), the elements
of \(L\cap L'\) centralizing \(N\) are exactly those of \(Z(N)\), so
`hθθ'` says that \(\theta'\) and \(\theta\) agree on
\(Z(N)=N\cap Z_G(N)\).

## Proofs

- `map_characterPart_eq`: the inclusion from left to right is
  `map_mem_characterPart` (module
  `Langlands.Covering.KazhdanPatterson.LocallyCharacterInduction`)
  applied to \(e\), the converse is the same for \(e^{-1}\).
  `characterPartEquivOfEquiv` restricts \(e\) to the parts
  (`LinearEquiv.ofSubmodules`).
- `characterPart_twist`: for \(y\in Y\) and \(c=\omega(j(y))\),
  \((c\,\pi(j(y))-\chi(y)c)^m=c^m(\pi(j(y))-\chi(y))^m\)
  (`smul_sub_algebraMap_mul`, module
  `Langlands.Covering.KazhdanPatterson.LagrangianInductionSymmetries`),
  and \(c^m\neq0\).
- `lagrangianRestrictionEquivOfEquiv` restricts \(e\) to the
  \(\theta\)-parts (`characterPartEquivOfEquiv`); it intertwines the
  actions of \(H\) because \(e\) intertwines those of \(G\).
- `lagrangianRestrictionTwistEquiv`: by `characterPart_twist` both sides
  act on the same subspace \(\pi^{(\theta)}\) of the space of \(\pi\),
  and the identity of it intertwines, since \(x\in H\) acts on both by
  \(\omega(x)\pi(x)\).
- `lagrangianRestrictionEquivOfIsLagrangian`: by
  `lagrangianInductionRestrictionEquiv` (module
  `Langlands.Covering.KazhdanPatterson.LagrangianInduction`),
  \(\pi\cong\operatorname{LI}_\theta\operatorname{LR}_\theta\pi\), and by
  `lagrangianInductionEquivOfIsLagrangian` (module
  `Langlands.Covering.KazhdanPatterson.LagrangianSubgroupIndependence`)
  this is isomorphic to
  \(\operatorname{LI}_{\theta'}\operatorname{LR}_\theta\pi\). Applying
  \(\operatorname{LR}_{\theta'}\) (`lagrangianRestrictionEquivOfEquiv`)
  and `lagrangianRestrictionInductionEquiv`
  (\(\operatorname{LR}_{\theta'}\operatorname{LI}_{\theta'}\tau\cong\tau\))
  gives
  \(\operatorname{LR}_{\theta'}\pi\cong\operatorname{LR}_\theta\pi\). The
  last step needs \(A\le L'\), which is
  `IsSpecialPair.le_of_isLagrangian`, and \(\theta'\) injective on \(A\),
  which is `injective_comp_inclusion_of_isLagrangian`: \(\theta'\) and
  \(\theta\) agree on the central subgroup \(A\) by `hθθ'`.
- `wellMatchedTransferEquivOfEquiv`: \(e\) gives
  \(\operatorname{LR}_{\theta_1}\pi\cong\operatorname{LR}_{\theta_1}\pi'\)
  (`lagrangianRestrictionEquivOfEquiv`), hence an isomorphism after
  composing with \(\iota^{-1}\) (`equivCompOfEq`) and after inducing
  (`lagrangianInductionEquivOfEquiv`, module
  `Langlands.Covering.KazhdanPatterson.LagrangianCharacterIndependence`).
- `wellMatchedTransferEquivOfIsLagrangian` applies the characterization
  `equivWellMatchedTransfer` of \(T\pi\) to \(\pi_2=T'\pi\). The
  representation \(T'\pi\) is locally-\(\chi_2\) on \(N_2\cap Z(G_2)\):
  it is locally the restriction of \(\theta_2'\) there
  (`isLocallyCharacter_wellMatchedTransfer`, with \(A_2\le L_2'\) and
  \(\theta_2'\) injective on \(A_2\) as above), and \(\theta_2'\) and
  \(\theta_2\) agree on \(N_2\cap Z(G_2)\) by `hθθ₂`. The isomorphism
  \[
  \operatorname{LR}_{\theta_2}(T'\pi)\cong
  \operatorname{LR}_{\theta_2'}(T'\pi)\cong
  \operatorname{LR}_{\theta_1'}\pi\circ\iota^{-1}\cong
  \operatorname{LR}_{\theta_1}\pi\circ\iota^{-1}
  \]
  is `lagrangianRestrictionEquivOfIsLagrangian` for the second pair, then
  `lagrangianRestrictionWellMatchedTransferEquiv` for the primed data,
  then `lagrangianRestrictionEquivOfIsLagrangian` for the first pair
  (using `hπ`) composed with \(\iota^{-1}\).
- `wellMatchedTransferTwistEquiv` applies `equivWellMatchedTransfer`
  for the twisted characters to \(\pi_2=(T\pi)\,\omega_2\). Since
  \(\omega_2\) is trivial on \(A_2\), \(\theta_2\,\omega_2|_{L_2}\) is
  injective on \(A_2\). The representation \((T\pi)\,\omega_2\) is
  locally the restriction of \(\theta_2\,\omega_2|_{L_2}\) on
  \(N_2\cap Z(G_2)\) by `isLocallyCharacter_wellMatchedTransfer` and
  `IsLocallyCharacter.twist` (module
  `Langlands.Covering.KazhdanPatterson.LagrangianInductionSymmetries`).
  The isomorphism
  \[
  \operatorname{LR}_{\theta_2\omega_2|_{L_2}}((T\pi)\,\omega_2)\cong
  (\operatorname{LR}_{\theta_2}T\pi)\,\omega_2|_{H_2}\cong
  (\operatorname{LR}_{\theta_1}\pi\circ\iota^{-1})\,\omega_2|_{H_2}
  =((\operatorname{LR}_{\theta_1}\pi)\,\omega_1|_{H_1})\circ\iota^{-1}
  \cong\operatorname{LR}_{\theta_1\omega_1|_{L_1}}(\pi\,\omega_1)\circ\iota^{-1}
  \]
  is `lagrangianRestrictionTwistEquiv` for the second pair, the twist
  (`Langlands.twistEquiv`) of
  `lagrangianRestrictionWellMatchedTransferEquiv`,
  `twist_transferRestriction` (as an isomorphism by
  `Langlands.equivOfRepresentationEq`, module
  `Langlands.Representation.Category.Twist`), and
  `lagrangianRestrictionTwistEquiv` for the first pair composed with
  \(\iota^{-1}\).

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Representation Theory 27 (2023),
1041–1087, [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659).
The source writes \(G\) for an \(A\)-covering
\(1\to A\to G\xrightarrow{p}\underline G\to1\) and \(\underline G\)
(underlined) for its base group.

- §3.3, printed p. 1049 (PDF p. 9): a character of a subgroup of the
  covering is genuine if its restriction to \(A\) is faithful.
- Proposition 3.10, printed p. 1051 (PDF p. 11): for a special pair
  \((H,N)\) and consistent genuine characters \(\chi\) of
  \(N\cap Z(G)=Z_N(G)\) and \(\psi\) of \(N\cap H\), "(1) There is an
  equivalence of categories ("Lagrangian induction") (3.13)
  \(\operatorname{LI}^{G,\chi}_{H,\psi}=\operatorname{LI}^{G,\chi}_{H,\psi,N}\colon
  M_\psi(H)\to M_\chi(G)\). Up to natural equivalence, this functor
  does not depend on additional choices." Part (3) ends: "and
  \(\operatorname{LR}^{G,\chi}_{H,\psi'}\) ("Lagrangian restriction")
  is an inverse to \(\operatorname{LI}^{G,\chi}_{H,\psi'}\)." Part (6)
  states (3.14),
  \(\operatorname{LI}^{G,\chi\omega|_{Z_N(G)}}_{H,\psi\omega|_H}
  (\tau\cdot\omega|_H)\simeq(\operatorname{LI}^{G,\chi}_{H,\psi}\tau)
  \cdot\omega\), "for any character \(\omega\) of \(\underline G\)".
- Proof of Proposition 3.10, printed p. 1052 (PDF p. 12): "The functor
  \(\operatorname{LI}^{G,\chi}_{H,\psi}\) is defined using a choice of a
  Lagrangian subgroup \(L\) of \(N\) and a character \(\theta\) of \(L\)
  that extends the character \(\chi\psi\) of
  \(Z(N)=(N\cap Z(G))(N\cap H)\)." The proof shows, printed
  pp. 1052–1053 (PDF pp. 12–13), that up to natural equivalence the
  functor is independent of the choice of \(\theta\) and of \(L\).
  Printed p. 1053 (PDF p. 13): "Part 3 is similar: an inverse
  \(\operatorname{LR}^{G,\chi}_{H,N}\) is given by
  \(\operatorname{Res}^{LH}_H(\operatorname{Res}^G_{LH}\pi)^{(\theta)}\)."
- Proposition 3.19, printed pp. 1058–1059 (PDF pp. 18–19): for
  well-matched special pairs \((H_i,N_i)\) and compatible genuine
  characters \(\chi_i\) of \(Z_{N_i}(G_i)\), there is an equivalence of
  categories
  \(\mathfrak F^{G_2,H_2,\chi_2}_{G_1,H_1,\chi_1}\colon M_{\chi_1}(G_1)\to
  M_{\chi_2}(G_2)\), and "for any character \(\omega\) of
  \(\underline G\)
  \((\mathfrak F^{G_2,H_2,\chi_2}_{G_1,H_1,\chi_1}\tau)\cdot\omega=
  \mathfrak F^{G_2,H_2,\chi_2\omega_2}_{G_1,H_1,\chi_1\omega_1}(\tau\cdot\omega)\)
  where \(\omega_i\) is the restriction of \(\omega\circ p_i\) to
  \(Z_{N_i}(G)\)."
- Proof of Proposition 3.19, printed p. 1059 (PDF p. 19): for a pair
  \((\psi_1,\psi_2)\) of congruous characters of \(H_i\cap N_i\)
  consistent with \(\chi_i\), (3.20)
  \(\mathfrak F^{G_2,H_2,\chi_2}_{G_1,H_1,\chi_1}=
  \operatorname{LI}^{G_2,\chi_2}_{H_2,\psi_2}\circ
  I^{H_2,\psi_2}_{H_1,\psi_1}\circ
  \operatorname{LR}^{G_1,\chi_1}_{H_1,\psi_1}\). "Using Proposition
  3.10 part 5, the functor
  \(\mathfrak F^{G_2,H_2,\chi_2}_{G_1,H_1,\chi_1}\) is independent of
  the choice of \(\psi_i\). The claimed properties of
  \(\mathfrak F^{G_2,H_2,\chi_2}_{G_1,H_1,\chi_1}\) follow directly from
  the corresponding properties of
  \(\operatorname{LI}^{G_i,\chi_i}_{H_i,\psi_i}\) (Proposition 3.10)."

Correspondence and differences:

- The source's \(\operatorname{LR}^{G,\chi}_{H,\psi}\) is defined
  through a Lagrangian subgroup \(L\) and a character \(\theta\) of \(L\)
  extending \(\chi\psi\) on \(Z(N)\); here \(L\) and \(\theta\) are
  explicit arguments, and \(\chi\) and \(\psi\) are the restrictions of
  \(\theta\) to \(N\cap Z(G)\) and \(N\cap H\). A character
  \(\theta'\) of \(L'\) extends the same \(\chi\psi\) exactly when it
  agrees with \(\theta\) on \(Z(N)\), which is `hθθ'`. The independence
  of \(\operatorname{LR}\) of \(L\) and \(\theta\)
  (`lagrangianRestrictionEquivOfIsLagrangian`) is not stated in the
  source; it follows from part (1) for
  \(\operatorname{LI}\) and from part (3), that
  \(\operatorname{LR}\) is an inverse of \(\operatorname{LI}\), and is
  derived here in that way.
- `lagrangianRestrictionTwistEquiv` is the counterpart for
  \(\operatorname{LR}\) of (3.14); the source does not state it. It is
  proved for every character \(\omega\) of \(G\), while the source's
  characters of \(\underline G\) correspond to the characters of \(G\)
  trivial on \(A=\ker p\).
- The independence of the transfer of \(L_i\) and \(\theta_i\)
  (`wellMatchedTransferEquivOfIsLagrangian`) is the independence of
  additional choices in part (1) of Proposition 3.10, carried through
  (3.20); the source does not state it separately. The restrictions of
  \(\theta_i\) and \(\theta_i'\) to \(H_i\cap N_i\) agree, so the
  source's \(\psi_i\) is fixed: \(H_i\cap N_i\le L_i\cap L_i'\)
  (`IsSpecialPair.inf_le_of_isLagrangian`) and \(N_i\) centralizes
  \(H_i\) (`IsSpecialPair.le_centralizer`), so `hθθ₁`, `hθθ₂` apply.
  The independence of the choice of
  \((\psi_1,\psi_2)\), which the source derives from part (5) of
  Proposition 3.10, is not formalized here.
- In the twisting statement of Proposition 3.19, \(\omega\) is a
  character of \(\underline G\) and the twists are by its pullbacks
  \(\omega\circ p_i\). Here \(\omega_1\), \(\omega_2\) are characters of
  \(G_1\), \(G_2\) with \(\omega_2\circ\iota=\omega_1\) on \(H_1\) and
  \(\omega_2\) trivial on \(A_2\). The pullbacks \(\omega\circ p_i\)
  satisfy these conditions when \(\iota\) lies over \(\underline H\), as
  in the source. The hypotheses \(\omega_1\) trivial on \(A_1\) and
  \(\theta_1\) injective on \(A_1\) are not needed, so
  `wellMatchedTransferTwistEquiv` is an algebraic generalization of the
  source statement.
- The source's \(\mathfrak F^{G_2,H_2,\chi_2\omega_2}_{G_1,H_1,\chi_1\omega_1}\)
  is formed with some pair of congruous characters of \(H_i\cap N_i\)
  consistent with \(\chi_i\omega_i\); here the transfer \(T^\omega\) is
  formed with \(\theta_i\,\omega_i|_{L_i}\), whose restrictions to
  \(N_i\cap Z(G_i)\) and \(H_i\cap N_i\) are \(\chi_i\,\omega_i\) and
  \(\psi_i\,\omega_i\). The source writes an equality of
  representations where the module gives an isomorphism.
- Genuineness of \(\chi\) and \(\chi_i\) is replaced by its algebraic
  consequence, injectivity of \(\theta\) and \(\theta_i\) on \(A\) and
  \(A_i\), and the inclusions \(A\le L\), \(A_i\le L_i\), which hold in
  the source since \(A\le Z(N)\le L\), are assumed.
- The isomorphisms are constructed for each representation; their
  naturality, and the compatibility of the transfer with
  contragredients stated in Proposition 3.19, are not formalized here.
  The groups carry no topology and the representations no smoothness
  condition. Induction is coinduction.
