# Centralizers, characters and Lagrangian subgroups in groups of Heisenberg type

This module proves parts (3), (4) and (5) of Kaplan, Lapid and Zou's
Lemma 3.6 on groups of Heisenberg type, the surjectivity part of (2),
and the existence of Lagrangian subgroups. Throughout, \(N\) is a group
and \(A\) a subgroup of \(N\). Parts (3) and (5) assume
`IsHeisenbergType A`: \(A\) is a finite cyclic subgroup of the centre
\(Z(N)\), every commutator \([x,y]=xyx^{-1}y^{-1}\) lies in \(A\), and
\(X=N/Z(N)\) is finite. Part (4) assumes only that \(L\) contains
\(A\) and that every commutator \([x,y]\) with \(x\in N\) and
\(y\in L\) lies in \(A\). A character of a subgroup \(L\) is any homomorphism
\(L\to\mathbb C^\times\). \(Z_N(L)\) is the centralizer
`centralizer (L : Set N)`.

## Embedding \(A\) into \(\mathbb C^\times\)

- `exists_injective_units_complex`: a finite cyclic group has an
  injective homomorphism into \(\mathbb C^\times\). It is the
  composition of an isomorphism with the group of
  \(|A|\)-th roots of unity in \(\mathbb C\) (Mathlib's
  `mulEquivOfCyclicCardEq` and `Complex.card_rootsOfUnity`) with the
  inclusion. `IsHeisenbergType.exists_injective` applies it to \(A\).
- `hasEnoughRootsOfUnity_complex`: \(\mathbb C\) has enough roots of
  unity for the exponent of a finite group, as Mathlib's duality for
  finite commutative groups requires.

## The pairing with values in \(\mathbb C^\times\)

Assume that every commutator lies in \(A\) and is central
(`CommutatorsCentral N`), and let \(j\colon A\to\mathbb C^\times\) be a
homomorphism.

- `quotientCenterCommGroup`: the commutative group structure on \(X\),
  from `quotient_center_mul_comm`.
- `commutatorElement_inv_left_of_central`: \([x^{-1},y]=[x,y]^{-1}\).
- `commutatorHom x` is \(y\mapsto[x,y]\) as a homomorphism \(N\to A\).
  `commutatorHom_eq_one_iff`: it is trivial exactly when \(x\) is
  central.
- `characterPairing` is the homomorphism
  \(X\to\operatorname{Hom}(X,\mathbb C^\times)\),
  \((xZ(N),yZ(N))\mapsto j([x,y])\) (`characterPairing_mk`). It is
  skew-symmetric (`characterPairing_swap`).
- `characterPairing_injective`: for injective \(j\) the pairing is
  injective, because \([x,y]=1\) for every \(y\) forces \(x\) to be
  central. `characterPairing_bijective`: if moreover \(X\) is finite, it
  is a bijection onto all characters of \(X\). The two sides have the
  same cardinality by Mathlib's
  `CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity`.
- `pairingPerp Y` is the orthogonal of a subgroup \(Y\) of \(X\):
  the \(q\) with \(\langle q,r\rangle=1\) for all \(r\in Y\)
  (`mem_pairingPerp`). For injective \(j\) and finite \(X\), it has
  \([X:Y]\) elements (`card_pairingPerp`). The bijection carries it
  onto the characters of \(X\) trivial on \(Y\), counted by Mathlib's
  `CommGroup.card_domRestrictHom_ker`. Hence its index is \(|Y|\)
  (`index_pairingPerp`), and `pairingPerp_pairingPerp` shows that the
  double orthogonal is \(Y\). It contains \(Y\) by skew-symmetry and has
  the same cardinality.
- `centralizer_comap_mk`: the centralizer of the preimage of \(Y\) in
  \(N\) is the preimage of the orthogonal of \(Y\).
  `comap_map_mk_of_center_le`: a subgroup containing \(Z(N)\) is the
  preimage of its image in \(X\).

## Lemma 3.6 (2) and (3)

Assume `IsHeisenbergType A` and let \(L\) be a subgroup of \(N\)
containing \(Z(N)\). The proofs fix an injective
\(j\colon A\to\mathbb C^\times\) and pass to the image \(Y\) of \(L\) in
\(X\).

- `centralizer_centralizer_eq`: \(Z_N(Z_N(L))=L\), equation (3.7).
  This is the double orthogonal of \(Y\) pulled back to \(N\).
- `relIndex_center_eq_index_centralizer`:
  \([L:Z(N)]=[N:Z_N(L)]\). Both sides equal \(|Y|\).
- `forall_centralizer_eq_one_iff`: a homomorphism \(\varphi\colon N\to A\)
  is trivial on \(Z_N(L)\) if and only if \(\varphi(y)=[x,y]\) for some
  \(x\in L\) and all \(y\). This is the statement that \(\iota\) maps
  \(L/Z(N)\) onto the homomorphisms \(N/Z_N(L)\to A\). For the forward
  direction, \(j\circ\varphi\) is a character of \(X\), hence of the form
  \(\langle q,\cdot\rangle\). The element \(q\) is orthogonal to the
  orthogonal of \(Y\), so \(q\in Y\). Injectivity of \(j\) returns the
  identity in \(A\).
- `exists_commutator_eq_of_center`: every homomorphism \(N\to A\)
  trivial on \(Z(N)\) is \(y\mapsto[x,y]\) for some \(x\). This is the
  case \(L=N\), the surjectivity of \(\iota\colon X\to\operatorname{Hom}(X,A)\)
  in part (2).

## Lemma 3.6 (4)

Let \(L\) be a subgroup containing \(A\) such that every commutator
\([x,y]\) with \(x\in N\) and \(y\in L\) lies in \(A\)
(hypotheses `hA` and `hAL`). Nothing else is assumed about \(A\): it
need not be central, cyclic or finite.

- `normal_of_commutator_mem_le`: such an \(L\) is normal. The
  commutator subgroup \([N,L]\) lies in \(A\le L\) (Mathlib's
  `Subgroup.commutator_le`), and a subgroup \(L\) with \([N,L]\le L\)
  is normal (Mathlib's `Subgroup.commutator_top_left_le_iff`). The
  remaining declarations of this section take normality of \(L\) as
  an instance argument.
- `conjCharacter χ g` is the character \(y\mapsto\chi(gyg^{-1})\) of a
  normal subgroup \(L\) (`conjCharacter_apply`), and
  `conjCharacter_conjCharacter` composes conjugations. It is defined as
  the Library's `Langlands.FiniteRep.AbelianNormalBrauer.conjChar L g⁻¹ χ`.
  That declaration needs only a group and a normal subgroup, and its
  value at \(a\) is \(\chi(g'^{-1}ag')\) for the conjugating element
  \(g'\). Taking \(g'=g^{-1}\) gives \(\chi(gag^{-1})\), the
  convention \(\chi^g(y)=\chi({}^g y)=\chi(gyg^{-1})\) of KLZ §2,
  printed pp. 1043–1044.
- `characterStabilizer L χ` is the subgroup \(N_\chi\): Mathlib's
  `MulAction.stabilizer N χ` for the Library's action
  `Langlands.FiniteRep.AbelianNormalBrauer.charAction L` of \(N\) on
  the characters of \(L\), which needs only a group and a normal
  subgroup. In that action \(g\) acts by `conjChar L g`, that is by
  \(\chi\mapsto(a\mapsto\chi(g^{-1}ag))\), so \(g\) fixes \(\chi\) in
  this action exactly when `conjCharacter χ g⁻¹ = χ`. Since a subgroup
  contains \(g\) exactly when it contains \(g^{-1}\)
  (`Subgroup.inv_mem_iff`), `mem_characterStabilizer` gives
  \(g\in N_\chi\) if and only if `conjCharacter χ g = χ`.
- `conjNormal_eq_inclusion_mul`: \(gyg^{-1}=[g,y]\,y\) inside \(L\),
  for \(g\in N\) and \(y\in L\).
- `characterStabilizer_eq_centralizer`: if \(\chi\) is faithful on
  \(A\) (the composite of \(\chi\) with the inclusion \(A\to L\) is
  injective), then \(N_\chi=Z_N(L)\). Indeed
  \(\chi(gyg^{-1})=\chi([g,y])\chi(y)\), and \(\chi([g,y])=1\) exactly
  when \([g,y]=1\).
- `le_centralizer_of_injective`: in particular \(L\le Z_N(L)\), so
  \(L\) is abelian. Every element of \(L\) fixes \(\chi\) under
  conjugation.
- `conjCharacter_apply_of_mem_center`: for any normal subgroup \(L\),
  any character \(\chi\) of \(L\) and any \(g\in N\), the conjugate
  \(\chi^g\) agrees with \(\chi\) at every element of \(L\) that is
  central in \(N\). No hypothesis on commutators is needed. It is used
  in part (5).

## Lemma 3.6 (5)

Assume `IsHeisenbergType A`, let \(L\) be a normal subgroup containing
\(Z(N)\), and let \(\chi\) be a character of \(L\) faithful on \(A\).

Every conjugate of \(\chi\) agrees with \(\chi\) on \(Z(N)\)
(`conjCharacter_apply_of_mem_center`). Since \(A\) is central and
contains every commutator, part (4) applies with \(A\le Z(N)\le L\).

- `conjCharacter_eq_conjCharacter_iff`: the conjugates by \(g\) and
  \(g'\) agree if and only if \(g'^{-1}g\in Z_N(L)\). The conjugate by
  \(g'\) agrees with \(\chi\) on \(A\), so it is again faithful on
  \(A\), and part (4) applies to it.
- `exists_conjCharacter_eq`: every character \(\psi\) of \(L\) that
  agrees with \(\chi\) on \(Z(N)\) is a conjugate of \(\chi\). The
  quotient \(\mu=\psi\chi^{-1}\) is trivial on \(Z(N)\cap L\). The
  Library's `Langlands.CommutatorTwistModel.exists_extend_character`,
  applied to \(Z(N)\), which contains every commutator, and to \(L\),
  extends it to a character of \(N\) trivial on \(Z(N)\). That
  character descends to a character of \(X\) (Mathlib's
  `QuotientGroup.lift`). For the embedding \(j=\chi|_A\), the
  character of \(X\) is \(\langle gZ(N),\cdot\rangle\) for some \(g\)
  by `characterPairing_bijective`. Then
  \(\chi(gyg^{-1})=\chi([g,y])\chi(y)=\mu(y)\chi(y)=\psi(y)\) for
  \(y\in L\).

Together, these say that \(N/Z_N(L)\) acts simply transitively by
conjugation on the characters of \(L\) extending \(\chi|_{Z(N)}\).

- `tfae_lagrangian`: for an abelian subgroup \(L\supseteq Z(N)\)
  (\(L\le Z_N(L)\)), the following are equivalent:
  (a) \([L:Z(N)]=[N:L]\); (b) \(Z_N(L)=L\); (c) every abelian subgroup
  containing \(L\) equals \(L\); (d) every homomorphism
  \(\varphi\colon N\to A\) trivial on \(L\) is \(y\mapsto[x,y]\) for
  some \(x\in L\).

  (a)⇔(b) follows from part (3) and \(L\le Z_N(L)\). For (b)⇒(c), an
  abelian \(L'\supseteq L\) lies in \(Z_N(L)=L\). For (c)⇒(b), an element
  \(g\in Z_N(L)\) generates with \(L\) an abelian subgroup (Mathlib's
  `Subgroup.isMulCommutative_closure`), which equals \(L\). (b)⇒(d) is
  `forall_centralizer_eq_one_iff`. For (d)⇒(b), let \(g\in Z_N(L)\).
  Then \(y\mapsto[g,y]\) is trivial on \(L\), so it equals
  \(y\mapsto[x,y]\) for some \(x\in L\). Hence \(x^{-1}g\) is central,
  and \(g\in L\).

## Lagrangian subgroups

- `IsLagrangian L` is the condition \(Z_N(L)=L\), condition (b) above.
  It implies that \(L\) contains \(Z(N)\) (`IsLagrangian.center_le`)
  and is abelian (`IsLagrangian.le_centralizer`).
- `index_center_eq_sq`: if \(L\) is Lagrangian, then
  \([N:Z(N)]=[N:L]^2\). By condition (a),
  \([N:Z(N)]=[N:L]\,[L:Z(N)]=[N:L]^2\).
- `exists_isLagrangian`: a Lagrangian subgroup exists. The subgroups
  containing \(Z(N)\) correspond to the subgroups of the finite group
  \(X\) (Mathlib's `QuotientGroup.comapMk'OrderIso`), so the abelian
  ones containing \(Z(N)\) form a finite set. A maximal member satisfies
  condition (c).
- `exists_index_center_eq_sq`: \([N:Z(N)]\) is a perfect square.

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Representation Theory 27 (2023),
1041–1087, [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659),
§3.2, printed pp. 1048–1049 (PDF pp. 8–9). On printed p. 1048 KLZ
define \((N,A)\) of Heisenberg type for an \(\ell\)-group \(N\) and a
finite cyclic subgroup \(A\) of \(Z(N)\), with \([N,N]\subset A\) and
\(X=N/Z(N)\) finite. Lemma 3.6 (2) gives the isomorphism
\(\iota\colon X\to\operatorname{Hom}(X,A)\). For a subgroup \(L\)
containing \(Z(N)\), Lemma 3.6 (3) states that \(\iota(L/Z(N))\) is
\(\operatorname{Hom}(N/Z_N(L),A)\), that \([L:Z(N)]=[N:Z_N(L)]\) and
(3.7). Part (4) states that \(N_\chi=Z_N(L)\) for a character \(\chi\)
of \(L\) with \(\chi|_A\) faithful, so \(L\) is abelian. Part (5), for
abelian \(L\) and such \(\chi\), states the simply transitive action and
the equivalence of (a)–(d). Condition (d) there is that
\(L/Z(N)\to\operatorname{Hom}(N/L,A)\), \(x\mapsto[x,\cdot]\), is an
isomorphism. On printed p. 1049 KLZ call the proof elementary. They
prove part (2) by finiteness after embedding \(A\) in
\(\mathbb C^\times\), and part (5) through the characters
\(\chi^x\chi^{-1}=\chi([x,\cdot])\). They call a subgroup satisfying
the conditions of part (5) Lagrangian, and note that Lagrangian
subgroups exist and that \([N:Z(N)]\) is a perfect square.

The proofs here are derived and follow that outline. The following
points differ from the source.

- The statements are algebraic. \(N\) is an arbitrary group, and
  characters are all homomorphisms to \(\mathbb C^\times\), without a
  continuity condition. No topology is used.
- Part (4) is proved under weaker hypotheses: \(A\le L\), and every
  commutator \([x,y]\) with \(x\in N\) and \(y\in L\) lies in \(A\).
  Neither the finiteness of \(X\) nor the cyclicity, finiteness or
  centrality of \(A\) is used, and \(L\) need not contain \(Z(N)\).
- In the first half of part (5), the hypothesis that \(L\) is abelian
  is not assumed, since by part (4) it follows from the existence of
  \(\chi\). The normality of \(L\) is an instance argument. Under the
  hypotheses of part (4) it holds by `normal_of_commutator_mem_le`, in
  particular for every \(L\supseteq Z(N)\) when \((N,A)\) is of
  Heisenberg type.
- Condition (d) is formalized as surjectivity of
  \(x\mapsto[x,\cdot]\) from \(L\) onto the homomorphisms \(N\to A\)
  trivial on \(L\). The map is injective on \(L/Z(N)\) by
  `commutatorHom_eq_one_iff`. The equivalence of (a)–(d) is proved for
  abelian \(L\supseteq Z(N)\) and does not use a character \(\chi\).
- `IsLagrangian` takes condition (b) alone as the definition. It
  implies that \(L\) is abelian and contains \(Z(N)\), and then (a)–(d)
  hold by `tfae_lagrangian`. KLZ state the conditions for abelian \(L\)
  that carry a character faithful on \(A\). The existence of such a
  character is not proved here.
- The identification of \(\operatorname{Hom}(X,A)\) with the
  Pontryagin dual and part (6) of the lemma, the equivalence of
  categories given by induction from a Lagrangian subgroup, are not
  formalized.
