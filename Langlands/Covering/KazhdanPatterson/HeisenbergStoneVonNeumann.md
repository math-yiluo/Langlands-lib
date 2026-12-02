# The Stone–von Neumann theorem for groups of Heisenberg type

This module formalizes, on objects, part (6) of Lemma 3.6 of Kaplan,
Lapid and Zou (see Sources), which their Remark 3.7 calls a version of
the classical Stone–von Neumann theorem. It also derives the
classical form of that theorem for groups of Heisenberg type, which the
source does not state: irreducibility and uniqueness of the induced
representation of a character of a Lagrangian subgroup that is
injective on \(A\). All
representations are complex representations of groups without
topology, on arbitrary complex vector spaces.

Let \(N\) be a group and \(A\) a subgroup such that \((N,A)\) is of
Heisenberg type (`hN : IsHeisenbergType A`, module
`Langlands.Covering.KazhdanPatterson.HeisenbergLagrangian`: \(A\) is
finite, cyclic and central, contains every commutator, and
\(N/Z(N)\) is finite). Let \(L\) be a Lagrangian subgroup of \(N\)
(`hLag : IsLagrangian L`: its centralizer is \(L\); it is abelian and
contains \(Z(N)\)) and \(\theta\colon L\to\mathbb C^\times\) a
character whose restriction to \(A\) is injective (`hθ`). The
Stone–von Neumann representation is the induced representation
\(\operatorname{Ind}_L^N\theta\) (`stoneVonNeumannRepresentation L θ`,
defined for every subgroup \(L\) and character \(\theta\) as an
abbreviation of the Library's `Langlands.FiniteRep.characterCoind L θ`,
module `Langlands.Representation.Finite.CharacterCoinduction`). Under
`hN`, `hLag` and `hθ`:

- \(\operatorname{Ind}_L^N\theta\) is irreducible
  (`isIrreducible_stoneVonNeumannRepresentation`);
- every irreducible representation \(\pi\) of \(N\) on which \(Z(N)\)
  acts through \(\theta\), that is \(\pi(z)=\theta(z)\) for
  \(z\in Z(N)\), is isomorphic to \(\operatorname{Ind}_L^N\theta\)
  (`nonempty_equiv_stoneVonNeumannRepresentation`);
- for a second Lagrangian subgroup \(L'\) (`hLag'`) and a character
  \(\theta'\) of \(L'\) agreeing with \(\theta\) on \(Z(N)\) (`hθθ'`),
  \(\operatorname{Ind}_{L'}^N\theta'\cong\operatorname{Ind}_L^N\theta\)
  (`nonempty_equiv_stoneVonNeumannRepresentation_of_isLagrangian`);
- part (6) of Lemma 3.6 on objects: for a representation \(\tau\) of
  \(Z(N)\) that is locally-\(\theta\) on \(Z(N)\) (`hτ`), the
  Lagrangian restriction of \(\operatorname{Ind}_L^N\tau[\theta]\) is
  isomorphic to \(\tau\) (`heisenbergRestrictionInductionEquiv`), and
  a representation \(\pi\) of \(N\) that is locally-\(\theta\) on
  \(Z(N)\) (`hπ`) is isomorphic to
  \(\operatorname{Ind}_L^N\tau[\theta]\) for its Lagrangian
  restriction \(\tau\) (`heisenbergInductionRestrictionEquiv`).

Induction is Mathlib's coinduction `Representation.coind`: for a
representation \(\rho\) of a subgroup \(K\) on a space \(V\),
\(\operatorname{Ind}_K^N\rho\) is the space of functions
\(f\colon N\to V\) with \(f(ky)=\rho(k)f(y)\) for \(k\in K\),
on which \(N\) acts by right translation. For the one-dimensional
representation `characterRepresentation θ` of \(L\) on
\(\mathbb C\), these are the functions \(f\colon N\to\mathbb C\)
with \(f(ly)=\theta(l)f(y)\) for \(l\in L\). Local \(\theta\)-ness
is the notion of the module
`Langlands.Covering.KazhdanPatterson.LocallyCharacterExtension`: every
vector is killed by a power of all the operators
\(\pi(z)-\theta(z)\), \(z\in Z(N)\), with an exponent common to all
\(z\).

The module `Langlands.Theta.Heisenberg.StoneVonNeumann` proves the
smooth Stone–von Neumann theorem for the Heisenberg group of a
non-degenerate alternating form over a nonarchimedean local field, a
different setting: for a nonzero space that group has an infinite
quotient by its centre, so it is not of Heisenberg type in the present
sense.

## The Lagrangian extension of a representation with a central character

This section works with a special pair. Let \(G\) be a group and
\(A\), \(H\), \(N\) subgroups forming a special pair
(`h : IsSpecialPair A H N`, module
`Langlands.Covering.KazhdanPatterson.SpecialPair`), \(L\le N\)
(`hLN`) Lagrangian in \(N\) (`hLag : IsLagrangian (L.subgroupOf N)`),
\(\theta\) a character of \(L\) and \(\tau\) a representation of
\(H\) that is locally-\(\theta\) on \(L\cap H\) (`hτ`).

- `lagrangianExtension_inclusion_left_of_centralCharacterCompatible`:
  if moreover \(L\cap H\) acts on \(\tau\) through \(\theta\)
  (`hc : CentralCharacterCompatible L H θ τ`), then \(L\) acts on the
  Lagrangian extension \(\tau[\theta]\) (`lagrangianExtension`, the
  representation of \(LH\) of the module
  `Langlands.Covering.KazhdanPatterson.LagrangianInduction`) through
  \(\theta\). Proof: \(\tau[\theta]\) is the Library's
  `locallyCharacterExtension` with \(Z=L\), and the Library's
  `centralCharacterExtension_eq_locallyCharacterExtension` (module
  `Langlands.Covering.KazhdanPatterson.LocallyCharacterExtension`)
  identifies it with the extension `centralCharacterExtension` of the
  module `Langlands.Covering.KazhdanPatterson.CentralCharacterExtension`,
  on which \(L\) acts through \(\theta\)
  (`centralCharacterExtension_inclusion_left`, same module). The
  remaining hypotheses of that identification are the ones from which
  `lagrangianExtension` is built (module
  `Langlands.Covering.KazhdanPatterson.LagrangianInduction`): \(L\)
  centralizes \(H\) (`IsSpecialPair.le_centralizer_of_le`), \(L\) is
  abelian (`le_centralizer_self_of_isLagrangian`), \([G:H]\ne0\)
  (`IsSpecialPair.index_ne_zero`) and \(g^{[G:H]}\in H\) for
  \(g\in G\) (`IsSpecialPair.pow_index_mem`).

## Lagrangian subgroups of a group of Heisenberg type

Here \(N\) is a group, \(A\) a subgroup and \(L\) a subgroup of
\(N\).

- `IsLagrangian.subgroupOf_top` (only `hL : IsLagrangian L`): \(L\),
  as a subgroup of the subgroup \(\top=N\), is Lagrangian in \(\top\).
  This is the form in which \(L\) enters the special pair
  \((Z(N),N)\) of `IsHeisenbergType.isSpecialPair` (module
  `Langlands.Covering.KazhdanPatterson.SpecialPair`), a special pair in
  the group \(N\) with \(H=Z(N)\) and the subgroup \(\top\) in the
  role of \(N\).
- `IsLagrangian.sup_center_eq` (only `hL`): \(L\sqcup Z(N)=L\), so the
  Lagrangian induction \(\operatorname{Ind}_{LZ(N)}^N\) of this special
  pair is induction from \(L\).
- `IsHeisenbergType.le_of_isLagrangian` (`hN`, `hLag`):
  \(A\le Z(N)\le L\).

## Part (6) of Lemma 3.6 on objects

Under `hN`, `hLag` and `hθ` (the restriction of \(\theta\) to \(A\),
through \(A\le L\), is injective):

- `heisenbergRestrictionInductionEquiv`: for a representation \(\tau\)
  of \(Z(N)\) that is locally-\(\theta\) on \(L\cap Z(N)=Z(N)\)
  (`hτ : LocallyCharacterCompatible L (center N) θ τ`), the Lagrangian
  restriction of \(\operatorname{Ind}_L^N\tau[\theta]\) is isomorphic
  to \(\tau\). It is the Library's
  `lagrangianRestrictionInductionEquiv` for the special pair
  \((Z(N),N)\).
- `isLocallyCharacter_top_inf_center` (only `hLag`): local
  \(\theta\)-ness of a representation of \(N\) on \(Z(N)\) is local
  \(\theta\)-ness on \(\top\cap Z(N)\), the group \(N\cap Z(G)\) of
  the special pair \((Z(N),N)\).
- `heisenbergInductionRestrictionEquiv`: a representation \(\pi\) of
  \(N\) that is locally-\(\theta\) on \(Z(N)\) (`hπ`) is isomorphic to
  \(\operatorname{Ind}_L^N\tau[\theta]\), where \(\tau\) is its
  Lagrangian restriction. It is the Library's
  `lagrangianInductionRestrictionEquiv` for the special pair
  \((Z(N),N)\); the hypotheses on \(A\) there (central, finite,
  cyclic) come from `hN`.

## The Stone–von Neumann representation

- `stoneVonNeumannRepresentation L θ`: for any group \(N\), subgroup
  \(L\) and character \(\theta\) of \(L\), the coinduction to \(N\) of
  the one-dimensional representation `characterRepresentation θ`
  (module `Langlands.Representation.Twist.Definitions`). It is an
  abbreviation (`abbrev`) of the Library's
  `Langlands.FiniteRep.characterCoind L θ` (module
  `Langlands.Representation.Finite.CharacterCoinduction`), which places
  no finiteness condition on \(N\), \(L\) or \(\theta\); the name
  records its role in the Stone–von Neumann theorem.
- `stoneVonNeumannRepresentation_apply_of_mem_center` (no hypothesis
  on \(N\)): an element \(z\in Z(N)\cap L\) acts by the scalar
  \(\theta(z)\), because \(f(yz)=f(zy)=\theta(z)f(y)\).
- `isIrreducible_stoneVonNeumannRepresentation` (`hN`, `hLag`, `hθ`):
  irreducibility, by Mackey's criterion for a normal subgroup of
  finite index (`isIrreducible_coind_of_conjugatesDisjoint`, module
  `Langlands.Covering.KazhdanPatterson.CoinductionIrreducible`). \(L\)
  is normal by the Library's `IsSpecialPair.normal_of_le` for the
  special pair \((Z(N),N)\), since \(A\le L\) (module
  `Langlands.Covering.KazhdanPatterson.LocallyCharacterDecomposition`),
  and has finite index because it contains \(Z(N)\), whose index is
  finite (`IsSpecialPair.finiteIndex`). The
  one-dimensional representation of \(\theta\) is irreducible
  (`isIrreducible_of_complex_finrank_eq_one`). A nonzero intertwining
  map from the conjugate \(\theta^x\) to \(\theta\) forces
  \(\theta^x=\theta\), that is, \(x\) lies in the stabilizer
  \(N_\theta\), and \(N_\theta=Z_N(L)=L\) by part (4) of Lemma 3.6
  (the Library's `characterStabilizer_eq_centralizer`) and the
  Lagrangian property; so for \(x\notin L\) every such map is zero.
- `nonempty_equiv_stoneVonNeumannRepresentation` (`hN`, `hLag`, `hθ`;
  `hπi : π.IsIrreducible`; `hπ`: \(\pi(z)v=\theta(z)v\) for
  \(z\in Z(N)\) and all \(v\)): \(\pi\cong\operatorname{Ind}_L^N\theta\).
  Proof: \(V\) is nontrivial because \(\pi\) is irreducible (the
  Library's `Langlands.CuspidalSupport.nontrivial_of_isIrreducible`,
  module
  `Langlands.Representation.CuspidalSupport.CuspidalTensorAssociationProof`).
  \(\pi\) is locally-\(\theta\) on \(Z(N)\) with exponent one,
  so `heisenbergInductionRestrictionEquiv` gives an isomorphism \(e\)
  from \(\pi\) to \(\operatorname{Ind}_L^N\tau[\theta]\) with
  \(\tau\) the Lagrangian restriction of \(\pi\). As a subspace of
  \(\pi\), \(\tau\) has \(Z(N)\) acting through \(\theta\), so \(L\)
  acts on \(\tau[\theta]\) through \(\theta\)
  (`lagrangianExtension_inclusion_left_of_centralCharacterCompatible`).
  The map \(w\mapsto(ew)(1)\) from \(\pi\) to \(\tau[\theta]\) is
  \(L\)-equivariant: it is the Library's evaluation at one
  `evaluationOne` (module
  `Langlands.Weil.Representation.InductionSemisimplicityProof`), an
  intertwining map from the restriction of
  \(\operatorname{Ind}_L^N\tau[\theta]\) to \(L\sqcup Z(N)=L\) to
  \(\tau[\theta]\), composed with the restriction of \(e\) to
  \(L\sqcup Z(N)\) and then restricted to \(L\), both by the Library's
  `restrictIntertwining` (module
  `Langlands.Representation.Clifford.Coinduction`).
  Pick \(v\ne0\), a point \(y\) with \((ev)(y)\ne0\) and a linear form
  \(u\) with \(u((ev)(y))\ne0\); then \(w\mapsto u((ew)(1))\) is a
  nonzero \(L\)-equivariant map from \(\pi\) to \(\theta\) (it does
  not vanish at \(\pi(y)v\)). Frobenius reciprocity
  (`coindLift`, `coindLift_ne_zero`, module
  `Langlands.Representation.Clifford.Coinduction`) turns it into a
  nonzero intertwining map
  \(\pi\to\operatorname{Ind}_L^N\theta\), and a nonzero intertwining
  map between irreducible representations is an isomorphism
  (`Langlands.FiniteRepresentation.SplitDegree.nonempty_equiv_of_ne_zero`,
  module `Langlands.Representation.Clifford.IrreduciblePullback`).
- `locallyCharacterCompatible_characterRepresentation_center` (only
  `hLag`): the one-dimensional representation of \(Z(N)\) afforded by
  the restriction of \(\theta\) is locally-\(\theta\) on
  \(L\cap Z(N)=Z(N)\), with exponent one.
- `lagrangianInductionEquivStoneVonNeumann` (`hN`, `hLag`; a
  representation \(\tau\) of \(Z(N)\) on \(\mathbb C\) that is
  locally-\(\theta\) on \(Z(N)\), `hτ`, and on which \(Z(N)\) acts
  through \(\theta\), `hc : CentralCharacterCompatible L (center N) θ τ`):
  an isomorphism from the Lagrangian induction
  \(\operatorname{Ind}_{LZ(N)}^N\tau[\theta]\) of the special pair
  \((Z(N),N)\) to \(\operatorname{Ind}_L^N\theta\). Since
  \(LZ(N)=L\) (`IsLagrangian.sup_center_eq`), the Library's
  `coindEquivOfEq` (module
  `Langlands.Covering.KazhdanPatterson.SpecialPairCompatibility`) moves
  the induction to \(L\); there \(\tau[\theta]\) is
  `characterRepresentation θ` because \(L\) acts on it through
  \(\theta\)
  (`lagrangianExtension_inclusion_left_of_centralCharacterCompatible`),
  and the Library's `coindEquivOfEquiv` (module
  `Langlands.Representation.Clifford.Coinduction`) induces the resulting
  equality of representations.
- `nonempty_equiv_stoneVonNeumannRepresentation_of_isLagrangian`
  (`hN`, `hLag`, `hθ`; a second Lagrangian subgroup \(L'\), `hLag'`,
  and a character \(\theta'\) of \(L'\) with
  \(\theta'(z)=\theta(z)\) for \(z\in Z(N)\), `hθθ'`):
  \(\operatorname{Ind}_{L'}^N\theta'\cong\operatorname{Ind}_L^N\theta\).
  Proof: let \(\tau\) be the one-dimensional representation of
  \(Z(N)\) afforded by \(\theta\); since \(\theta'\) agrees with
  \(\theta\) on \(Z(N)\), \(Z(N)\) also acts on \(\tau\) through
  \(\theta'\). The Library's `lagrangianInductionEquivOfIsLagrangian`
  (module
  `Langlands.Covering.KazhdanPatterson.LagrangianSubgroupIndependence`),
  for the special pair \((Z(N),N)\) with kernel \(A\) (central,
  finite and cyclic by `hN`), gives
  \(\operatorname{Ind}_{LZ(N)}^N\tau[\theta]\cong
  \operatorname{Ind}_{L'Z(N)}^N\tau[\theta']\); its agreement
  hypothesis on \(L\cap L'\cap Z_N(N)\) is `hθθ'`, as the
  centralizer of \(\top\) is \(Z(N)\), and its local
  compatibility of \(\tau\) with \(\theta'\) is the Library's
  `IsSpecialPair.locallyCharacterCompatible_of_isLagrangian`.
  `lagrangianInductionEquivStoneVonNeumann`, for \((L,\theta)\) and
  for \((L',\theta')\), identifies the two sides with
  \(\operatorname{Ind}_L^N\theta\) and
  \(\operatorname{Ind}_{L'}^N\theta'\), and the inverse of the
  composite has the stated orientation.

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Representation Theory 27 (2023),
1041–1087, [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659).

- §2, printed p. 1044 (PDF p. 4): a representation \(\pi\) of an
  abelian group \(A\) is locally-\(\chi\) if for every \(v\) there is
  \(m\ge0\) with \((\pi(a)-\chi(a))^mv=0\) for all \(a\in A\);
  \(M_\chi(A)\) is the category of such representations.
- §3.2, printed p. 1048 (PDF p. 8): "Let \(N\) be an \(\ell\)-group and
  let \(A\) be a finite cyclic subgroup of \(Z(N)\). We will say that
  the pair \((N,A)\) (or simply \(N\) itself) is of Heisenberg type if
  \([N,N]\subset A\) and the group \(X=N/Z(N)\) is finite."
- Lemma 3.6, printed p. 1048 (PDF p. 8): "(4) Suppose that there
  exists a character \(\chi\) of \(L\) such that \(\chi|_A\) is
  faithful. Then, \(N_\chi=Z_N(L)\). In particular, \(L\) is abelian."
  "(6) Let \(\psi\) be a character of \(Z(N)\) such that \(\psi|_A\) is
  faithful. Suppose that \(L\) is a maximal abelian subgroup of \(N\)
  and \(\chi\) is an extension of \(\psi\) to \(L\). Then, the functor
  \(M_\psi(Z(N))\to M_\psi(N)\), \(\tau\mapsto\operatorname{Ind}_L^N
  \tau[\chi]\) is an equivalence of categories."
- Proof of Lemma 3.6, printed p. 1049 (PDF p. 9): "Part 6 follows by
  combining Lemma 3.4 for \(Z(G)\le L\) and Lemma 3.3 for \(L\le N\) –
  the latter is applicable since \(N_\chi=L\)." After the proof: "We
  call a subgroup \(L\) of \(N\) satisfying the conditions of
  Lemma 3.6 part 5 a Lagrangian subgroup of \(N\)."
- Remark 3.7, printed p. 1049 (PDF p. 9): "The last part of Lemma 3.6
  is a version of the classical Stone–von-Neumann theorem. Note that
  the functor depends on the choice of \(L\) and \(\chi\) although its
  domain and codomain do not."
- Proposition 3.10 (1), printed p. 1051 (PDF p. 11): "There is an
  equivalence of categories (“Lagrangian induction”)
  \(LI^{G,\chi}_{H,\psi}\colon M_\psi(H)\to M_\chi(G)\). Up to
  natural equivalence, this functor does not depend on additional
  choices." Its proof, printed pp. 1052–1053 (PDF pp. 12–13): "To show
  independence of \(L\), suppose that \(L'\) is another Lagrangian
  subgroup of \(N\) and \(\theta'\) is a character of \(L'\)
  extending \(\chi\psi\). […] Thus, up to natural equivalence,
  \(LI^{G,\chi}_{H,\psi}\) is independent of the choice of \(L\)."
  Its formalization in the Library,
  `lagrangianInductionEquivOfIsLagrangian`, is used here for the
  independence theorem.

Correspondence and differences:

- The source's \(N\) is an \(\ell\)-group and its representations are
  smooth; here \(N\) carries no topology and the representations no
  smoothness condition. Induction is coinduction, from a subgroup of
  finite index.
- The source's \(\psi\) is \(\theta\) restricted to \(Z(N)\), and its
  \(\chi\) is \(\theta\). Lagrangian subgroups are those equal to their
  centralizer, condition (b) of Lemma 3.6 (5); for abelian subgroups
  containing \(Z(N)\) it is equivalent to condition (c), the maximal
  abelian condition used in part (6) (the Library's
  `tfae_lagrangian`). The source's \(\tau[\chi]\) is the extension of
  \(\tau\) to \(LZ(N)=L\) of its Lemma 3.4, the Library's
  `lagrangianExtension` for the special pair \((Z(N),N)\).
- Part (6) is formalized on objects: the two functors are inverse to
  each other up to isomorphism on each object. Naturality of these
  isomorphisms and the action on morphisms are not formalized.
- The irreducibility of \(\operatorname{Ind}_L^N\theta\), the
  classification of the irreducible representations with central
  character \(\theta|_{Z(N)}\), and the independence of \(L\) and of
  \(\theta\) beyond \(\theta|_{Z(N)}\) are not stated in the source;
  they are derived here (as described above) and are the classical
  form of the Stone–von Neumann theorem to which Remark 3.7 refers. The
  irreducibility is proved from part (4) and Mackey's criterion, the
  classification from part (6) and Frobenius reciprocity, as described
  above. The independence of the isomorphism class of \(L\) and
  \(\theta\) is the Library's formalization of the proof of
  Proposition 3.10 (1) (`lagrangianInductionEquivOfIsLagrangian`)
  applied to one-dimensional \(\tau\); it is compatible with
  Remark 3.7, which concerns the functor, not the image of one
  object.
- The irreducible representations \(\pi\) in the classification are
  not assumed finite-dimensional; their central character is the
  scalar condition \(\pi(z)=\theta(z)\) on \(Z(N)\).
