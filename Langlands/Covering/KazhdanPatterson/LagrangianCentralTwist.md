# Twisting by characters of G/H through the centre of N

This module formalizes, on objects, Remark 3.11 of Kaplan, Lapid and
Zou (see Sources): the twist of a representation of \(G\) by a
character of \(\Gamma=G/H\) depends, up to isomorphism, only on the
restriction of the character to \(\Gamma'=Z_N(G)H/H\), and when
\(\Gamma\) is abelian the twists by characters of \(\Gamma\) are the
twists by characters of \(\Gamma'\). All representations are complex
representations of groups without topology, on arbitrary complex vector
spaces.

Let \(G\) be a group and \(A\), \(H\), \(N\) subgroups of \(G\) forming
a special pair (`h : IsSpecialPair A H N`, module
`Langlands.Covering.KazhdanPatterson.SpecialPair`; \(G\) plays the role
of the source's covering group and \(A\) of the kernel of the
covering), with \(A\) central in \(G\) (`hAc : A ≤ center G`), finite
and cyclic (`[IsCyclic A] [Finite A]`). Let \(L\) be a subgroup of
\(G\) with \(A\le L\le N\) (`hAL`, `hLN`) that is Lagrangian in \(N\)
(`hLag : IsLagrangian (L.subgroupOf N)`, module
`Langlands.Covering.KazhdanPatterson.HeisenbergLagrangian`: its
centralizer in \(N\) is \(L\)), and \(\theta\colon L\to\mathbb C^\times\)
a character injective on \(A\) (`hθ`). Let \(\pi\) be a representation
of \(G\) on a complex vector space \(V\) that is locally-\(\chi\) on
\(Z_N(G)=N\cap Z(G)\) for the restriction \(\chi\) of \(\theta\)
(`hπ`). The main results are:

- `twistEquivTwistOfEqOnInfCenter`: for characters
  \(\omega,\omega'\colon G\to\mathbb C^\times\) trivial on \(H\)
  (`hωH`, `hω'H`) that agree on \(Z_N(G)\) (`hωZ`),
  \(\pi\,\omega\cong\pi\,\omega'\).
- `twist_orbit_eq_centralTwist_orbit`: suppose moreover that every
  commutator \(gkg^{-1}k^{-1}\) of \(G\) lies in \(H\) (`hH`, i.e.
  \(\Gamma\) is abelian). Every character \(c\) of \(Z_N(G)\) trivial on
  \(Z_N(G)\cap H\) extends to a character
  `centralTwistCharacter hH c hc` of \(G\) trivial on \(H\), and the
  twists of \(\pi\) by the characters of \(G\) trivial on \(H\) are, up
  to isomorphism, exactly its twists by these extensions.

The twist \(\rho\,\omega\colon x\mapsto\omega(x)\rho(x)\) is the
Library's `Langlands.twist` (module
`Langlands.Representation.Twist.Definitions`), and an isomorphism of
representations is Mathlib's `Representation.Equiv`.
`IsLocallyCharacter π j χ` (module
`Langlands.Covering.KazhdanPatterson.LocallyCharacterExtension`) says
that every vector is killed by a power of all the operators
\(\pi(j(y))-\chi(y)\), with an exponent common to all \(y\); here \(j\)
is the inclusion of \(N\cap Z(G)\), and \(\chi\) is \(\theta\) composed
with the inclusion of \(N\cap Z(G)\) in \(L\)
(`inf_center_le_of_isLagrangian`, module
`Langlands.Covering.KazhdanPatterson.LagrangianInduction`). "\(\omega\)
is trivial on \(H\)" is `∀ x ∈ H, ω x = 1`, and "\(\omega\) and
\(\omega'\) agree on \(Z_N(G)\)" is `∀ z ∈ N ⊓ center G, ω z = ω' z`.

## Results

- `exists_extend_inf_center` (`hH` only): a character \(c\) of
  \(Z_N(G)\) with \(c(z)=1\) for \(z\in Z_N(G)\cap H\) (`hc`) extends
  to a character of \(G\) trivial on \(H\). This is the Library's
  `CommutatorTwistModel.exists_extend_character` (module
  `Langlands.Representation.CommutatorTwistModel`) for the subgroup
  \(Z_N(G)\) and \(Z=H\): a character of a subgroup, trivial on its
  intersection with a subgroup containing every commutator, extends to a
  character of \(G\) trivial on that subgroup.
- `IsSpecialPair.eqOn_centralizer_of_eqOn_inf_center` (`h`, `hAc`,
  `[IsCyclic A] [Finite A]`): characters \(\omega,\omega'\) of \(G\)
  trivial on \(H\) that agree on \(Z_N(G)\) agree on every
  \(z\in N\) commuting with all of \(N\), that is on \(Z(N)\). By the
  Library's `IsSpecialPair.centralizer_right_eq_sup_center` (module
  `Langlands.Covering.KazhdanPatterson.SpecialPairDuality`, Lemma 3.9 (5),
  (3.9g)), \(Z_G(N)=Z_N(G)H\), so \(z=ay\) with \(a\in Z_N(G)\),
  \(y\in H\) (\(H\) is normal, `h.normal`, and Mathlib's
  `Subgroup.mem_sup_of_normal_right`), and
  \(\omega(z)=\omega(a)=\omega'(a)=\omega'(z)\).
- `twistEquivTwistOfEqOnInfCenter`: the Library's
  `twistEquivTwistOfEqOn` (module
  `Langlands.Covering.KazhdanPatterson.LagrangianInductionSymmetries`,
  the last statement of Proposition 3.10 (6)) gives
  \(\pi\,\omega\cong\pi\,\omega'\) when \(\omega=\omega'\) on \(H\) and
  on \(Z(N)\); both hold by the hypotheses and the previous lemma.
- `centralTwistCharacter hH c hc`: a chosen extension of \(c\) as in
  `exists_extend_inf_center`; `centralTwistCharacter_apply` says that it
  extends \(c\), and `centralTwistCharacter_eq_one` that it is trivial on
  \(H\).
- `twistEquivCentralTwist` (`hH`): for every character \(\omega\) of
  \(G\) trivial on \(H\) whose restriction to \(Z_N(G)\) is \(c\)
  (`hωc`), \(\pi\,\omega\cong\pi\cdot\)`centralTwistCharacter hH c hc`,
  by `twistEquivTwistOfEqOnInfCenter`. So the twist by \(c\) does not
  depend on the extension up to isomorphism.
- `twist_orbit_eq_centralTwist_orbit` (`hH`): both directions. A
  character \(\omega\) trivial on \(H\) gives \(c=\omega|_{Z_N(G)}\),
  trivial on \(Z_N(G)\cap H\), and `twistEquivCentralTwist`; conversely
  `centralTwistCharacter hH c hc` is itself trivial on \(H\).

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Representation Theory 27 (2023),
1041–1087, [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659).

- Lemma 3.6 (2), printed p. 1048 (PDF p. 8): "PD(X) is the Pontryagin
  dual of X".
- §3.3, printed p. 1049 (PDF p. 9): \(G\) is an \(A\)-covering of the
  base group with \(A\) central and finite cyclic, and a character is
  genuine if its restriction to \(A\) is faithful.
- Lemma 3.9 (5), (3.9g), printed p. 1050 (PDF p. 10):
  \(Z_G(N)=Z_N(G)H\).
- Proposition 3.10 (6), printed p. 1051 (PDF p. 11): "Thus, for any
  \(\pi\in M_\chi(G)\), up to isomorphism \(\pi\cdot\omega\) depends
  only on the restriction of \(\omega\) to \(HZ(N)\)."
- Remark 3.11, printed p. 1054 (PDF p. 14): "Let
  \(\Gamma'=Z_N(G)/Z_{N\cap H}(G)=Z_N(G)H/H\le\Gamma\). Suppose that
  \(\Gamma\) is abelian, so that the restriction map
  \(\operatorname{PD}(\Gamma)\to\operatorname{PD}(\Gamma')\) is
  surjective. Let \(\pi\) be a genuine irreducible representation of
  \(G\) and \(\omega\in\operatorname{PD}(\Gamma)\). Then, up to
  isomorphism the twist of \(\pi\) by \(\omega\) depends only on the
  restriction of \(\omega\) to \(\Gamma'\). Thus, we will use the
  notation \(\pi\cdot\omega\) for \(\omega\in\operatorname{PD}(\Gamma')\).
  The \(\operatorname{PD}(\Gamma)\)-orbit of \(\pi\) in
  \(\operatorname{Irr}(G)\) coincides with its
  \(\operatorname{PD}(\Gamma')\)-orbit." Here \(\Gamma=G/H\)
  (Proposition 3.10 (7), printed p. 1052, PDF p. 12).

Correspondence and differences:

- A character of \(\Gamma=G/H\) is here a character \(\omega\) of \(G\)
  trivial on \(H\), and a character of
  \(\Gamma'=Z_N(G)H/H\cong Z_N(G)/(Z_N(G)\cap H)\) a character \(c\) of
  \(Z_N(G)\) trivial on \(Z_N(G)\cap H\); restriction from \(\Gamma\) to
  \(\Gamma'\) is restriction of \(\omega\) to \(Z_N(G)\). The groups
  carry no topology. As \(H\) has finite index in \(G\) (the field
  `finiteIndex` of `IsSpecialPair`), \(\Gamma\) is finite and its
  characters take values in roots of unity, as do those of \(\Gamma'\).
- The surjectivity of the restriction map is
  `exists_extend_inf_center`; the source's notation
  \(\pi\cdot\omega\) for \(\omega\in\operatorname{PD}(\Gamma')\) is
  formalized as the twist by the chosen extension
  `centralTwistCharacter`, with `twistEquivCentralTwist` showing that
  any other extension gives an isomorphic twist.
- The source takes \(\pi\) genuine and irreducible. Here \(\pi\) is any
  representation that is locally-\(\chi\) on \(Z_N(G)\) for the
  restriction \(\chi\) of a character \(\theta\) of \(L\) injective on
  \(A\); `hθ` is genuineness in the sense of §3.3. The condition `hπ` is
  the one under which the Library's `twistEquivTwistOfEqOn` holds; the
  module does not derive it from irreducibility. The first statement
  does not use that \(\Gamma\) is abelian. The source states the
  remark without proof; the derivation from Proposition 3.10 (6) and
  (3.9g) is the one written above.
- The isomorphisms are constructed for each \(\pi\); their naturality is
  not formalized.
