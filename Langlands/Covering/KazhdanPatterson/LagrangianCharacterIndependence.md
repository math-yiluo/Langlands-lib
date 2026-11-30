# Independence of the Lagrangian induction of the character

This module proves, on objects, the first half of the independence
statement in part (1) of Proposition 3.10 of Kaplan, Lapid and Zou (see
Sources): the Lagrangian induction does not depend, up to isomorphism,
on the character \(\theta\) of the Lagrangian subgroup. All
representations are complex representations of groups without
topology, on arbitrary complex vector spaces.

Let \(G\) be a group and \(A\), \(H\), \(N\) subgroups of \(G\) forming
a special pair (`h : IsSpecialPair A H N`, module
`Langlands.Covering.KazhdanPatterson.SpecialPair`; \(G\) plays the role
of the source's cover \(\widetilde G\) and \(A\) of its kernel). Let
\(L\) be a subgroup of \(G\) with \(L\le N\) (`hLN`) that is Lagrangian
in \(N\) (`hLag : IsLagrangian (L.subgroupOf N)`: its centralizer in
\(N\) is \(L\)), with \(A\le L\) (`hAL`), and let
\(\theta,\theta'\colon L\to\mathbb C^\times\) be characters, \(\theta\)
injective on \(A\) (`hθ`). Assume that \(A\) is central
(`hAc : A ≤ center G`), finite and cyclic (`[IsCyclic A] [Finite A]`).
If \(\theta'\) agrees with \(\theta\) on \(Z(N)=N\cap Z_G(N)\)
(`hθθ'`), then for every representation \(\tau\) of \(H\) that is
locally-\(\theta\) on \(L\cap H\) (`hτ`) there is an isomorphism
\[
\operatorname{Ind}_{LH}^{G}\tau[\theta]\cong
\operatorname{Ind}_{LH}^{G}\tau[\theta']
\]
(`lagrangianInductionEquivOfEqOn`). The main step is Lemma 3.6 (5) of
the source in this setting: under `h`, `hLN`, `hLag`, `hAL`, `hθ`,
`hAc` and \(L\) normal in \(G\), the characters of \(L\) that agree
with \(\theta\) on \(Z(N)\) are exactly the conjugates
\(y\mapsto\theta(nyn^{-1})\) of \(\theta\) by elements \(n\in N\)
(`IsSpecialPair.exists_conjCharacter_eq_iff_of_isLagrangian`).

The Lagrangian extension \(\tau[\theta]\), the Lagrangian induction
\(\operatorname{LI}_\theta\tau=\operatorname{Ind}_{LH}^G\tau[\theta]\)
and the Lagrangian restriction
\(\operatorname{LR}_\theta\pi=\pi^{(\theta)}|_H\) are
`lagrangianExtension`, `lagrangianInduction` and
`lagrangianRestriction` of the module
`Langlands.Covering.KazhdanPatterson.LagrangianInduction`; induction is
Mathlib's coinduction `Representation.coind`. The character
`conjCharacter θ g` (module
`Langlands.Covering.KazhdanPatterson.HeisenbergLagrangian`) is
\(y\mapsto\theta(gyg^{-1})\), for \(L\) normal in \(G\).
`LocallyCharacterCompatible L H θ τ` (module
`Langlands.Covering.KazhdanPatterson.LocallyCharacterExtension`) says
that every vector is killed by a power of all the operators
\(\tau(z)-\theta(z)\), \(z\in L\cap H\), with an exponent common to all
\(z\). The sections below list, for each result, which of the
hypotheses it uses.

## Conjugating character parts

Here \(L\) is a normal subgroup of \(G\), \(\pi\) a representation of
\(G\) on \(V\) and \(\psi\) a character of \(L\). The \(\psi\)-part
\(V^{(\psi)}\) is `characterPart π L.subtype ψ` (module
`Langlands.Covering.KazhdanPatterson.LocallyCharacterInduction`).

- `conjCharacter_conjCharacter_inv`: conjugating \(\psi\) by
  \(g^{-1}\) and then by \(g\) gives \(\psi\).
- `apply_inv_mem_characterPart`: \(\pi(g^{-1})\) maps the part of the
  character \(y\mapsto\psi(g^{-1}yg)\) into \(V^{(\psi)}\); this is
  `apply_mem_characterPart_conj` of the module
  `Langlands.Covering.KazhdanPatterson.LocallyCharacterInduction`
  applied to \(g^{-1}\).
- `characterPartConjEquiv` (with `characterPartConjEquiv_apply`): for
  \(\psi'(y)=\psi(g^{-1}yg)\), the linear isomorphism
  \(V^{(\psi)}\to V^{(\psi')}\), \(v\mapsto\pi(g)v\), with inverse
  \(\pi(g^{-1})\).

## Isomorphisms of Lagrangian restrictions and inductions

Here `h`, `hLN` and `hLag` are assumed.

- `lagrangianRestrictionConjEquiv` (also \(L\) normal in \(G\)): for
  \(g\in N\) and \(\theta'(y)=\theta(g^{-1}yg)\), the map \(\pi(g)\) is
  an isomorphism \(\operatorname{LR}_\theta\pi\cong
  \operatorname{LR}_{\theta'}\pi\) of representations of \(H\), since
  \(N\) centralizes \(H\).
- `lagrangianExtensionEquiv`: an isomorphism \(\sigma\cong\tau\) of
  representations of \(H\) that are locally-\(\theta\) on \(L\cap H\)
  is an isomorphism \(\sigma[\theta]\cong\tau[\theta]\) with the same
  linear map, by `locallyCharacterExtensionMap` of the module
  `Langlands.Covering.KazhdanPatterson.LocallyCharacterExtension` (the
  restriction functor of Lemma 3.4 (1) is full).
- `lagrangianInductionEquivOfEquiv`: hence
  \(\operatorname{LI}_\theta\sigma\cong\operatorname{LI}_\theta\tau\),
  by the Library's `Clifford.coindEquivOfEquiv` (module
  `Langlands.Representation.Clifford.Coinduction`).
- `IsSpecialPair.locallyCharacterCompatible_of_eqOn` (`h` and `hLN`
  only): if \(\theta'\) agrees with \(\theta\) on \(L\cap Z_G(N)\), a
  representation of \(H\) that is locally-\(\theta\) on \(L\cap H\) is
  locally-\(\theta'\) there, since \(L\cap H\le H\cap N\le Z_G(N)\)
  (`IsSpecialPair.inf_le_centralizer_right`, Lemma 3.9 (1)).

## Lemma 3.6 (5) for a Lagrangian subgroup of a special pair

`IsSpecialPair.exists_conjCharacter_eq_iff_of_isLagrangian` (`h`,
`hLN`, `hLag`, `hAL`, `hθ`, `hAc`, \(L\) normal in \(G\)): there is
\(n\in N\) with \(\theta'(y)=\theta(nyn^{-1})\) for all \(y\in L\)
exactly when \(\theta'(z)=\theta(z)\) for all \(z\in L\) commuting with
every element of \(N\), that is, for all \(z\in Z(N)\) (since
\(Z(N)\le L\)).

- A conjugate by \(n\in N\) agrees with \(\theta\) on elements that
  commute with \(n\).
- Conversely, \(\theta'\) agrees with \(\theta\) on
  \(L\cap Z(G)\le Z(N)\), so \(\theta'\) is the conjugate of \(\theta\)
  by some \(g\in G\), by `IsSpecialPair.exists_conjCharacter_eq_iff`
  (Lemma 3.9 (6), module
  `Langlands.Covering.KazhdanPatterson.SpecialPairDuality`). For
  \(z\in Z(N)\), which lies in \(L\) by
  `mem_of_mem_center_of_isLagrangian`, conjugation gives
  \(gzg^{-1}=[g,z]z\) with \([g,z]\in A\)
  (`conjNormal_eq_inclusion_mul`), so
  \(\theta([g,z])=\theta'(z)\theta(z)^{-1}=1\) and \([g,z]=1\) by
  injectivity on \(A\). Thus \(g\) centralizes \(Z(N)\), and
  \(Z_G(Z(N))=NH\) (`IsSpecialPair.centralizer_center_eq`, Lemma 3.9
  (5), (3.9b)) gives \(g=ny\) with \(n\in N\) and \(y\in H\). Since
  \(H\) centralizes \(L\), the conjugate by \(y\) fixes every character
  (`conjCharacter_of_mem`), so \(\theta'\) is the conjugate by \(n\).
- `injective_comp_inclusion_of_eqOn` (`hAL`, `hθ`, `hAc` only): a
  character \(\theta'\) of \(L\) agreeing with \(\theta\) on the
  elements of \(L\) that commute with every element of \(N\) is again
  injective on \(A\), since \(A\) is central and contained in \(L\).

The source states Lemma 3.6 (5) inside the Heisenberg-type group \(N\)
itself; that form is `exists_conjCharacter_eq` of the module
`Langlands.Covering.KazhdanPatterson.HeisenbergLagrangian`. Here \(L\)
is a subgroup of \(G\) and the conjugation is in \(G\), and the proof
goes through Lemma 3.9 (6) and (3.9b) as described above.

## Independence of the character

`lagrangianInductionEquivOfEqOn` (`h`, `hLN`, `hLag`, `hAL`, `hθ`,
`hAc`, `[IsCyclic A]`, `[Finite A]`, `hθθ'`, `hτ`): the isomorphism
\(\operatorname{LI}_\theta\tau\cong\operatorname{LI}_{\theta'}\tau\)
of the opening paragraph. Write \(\pi=\operatorname{LI}_\theta\tau\).

- \(L\) is normal in \(G\) (`IsSpecialPair.normal_of_le`, module
  `Langlands.Covering.KazhdanPatterson.LocallyCharacterDecomposition`),
  and \(\theta'\) is injective on \(A\)
  (`injective_comp_inclusion_of_eqOn`).
- \(\pi\) is locally-\(\chi\) on \(N\cap Z(G)\) for the restriction
  \(\chi\) of \(\theta\) (`isLocallyCharacter_lagrangianInduction`), and
  \(\theta'\) has the same restriction there. By
  `lagrangianInductionRestrictionEquiv` (Proposition 3.10 (1) for
  \(\theta'\)), \(\pi\cong\operatorname{LI}_{\theta'}(\operatorname{LR}_{\theta'}\pi)\).
- By the previous section, \(\theta'(y)=\theta(nyn^{-1})\) for some
  \(n\in N\), so `lagrangianRestrictionConjEquiv` with \(g=n^{-1}\)
  gives \(\operatorname{LR}_\theta\pi\cong\operatorname{LR}_{\theta'}\pi\),
  and `lagrangianRestrictionInductionEquiv` gives
  \(\operatorname{LR}_\theta\pi\cong\tau\).
- Composing, \(\operatorname{LR}_{\theta'}\pi\cong\tau\), and
  `lagrangianInductionEquivOfEquiv` for \(\theta'\) gives
  \(\pi\cong\operatorname{LI}_{\theta'}\tau\).

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Representation Theory 27 (2023),
1041–1087, [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659).

- Lemma 3.4 (1), printed p. 1047 (PDF p. 7): for \(G=HL\) with
  \(L\le Z(G)\) and a character \(\chi\) of \(L\) extending \(\psi\) on
  \(L\cap H\), the restriction functor
  \(\operatorname{Res}^G_H\colon M_\chi(G)\to M_\psi(H)\) is an
  isomorphism of categories; every \(\tau\in M_\psi(H)\) has a unique
  locally-\(\chi\) extension \(\tau[\chi]\).
- Lemma 3.6 (5), printed p. 1048 (PDF p. 8): for \((N,A)\) of
  Heisenberg type, \(L\) an abelian subgroup of \(N\) containing
  \(Z(N)\) and \(\chi\) a character of \(L\) with \(\chi|_A\) faithful,
  \(N/Z_N(L)\) acts simply transitively by conjugation on the set of
  characters of \(L\) that extend \(\chi|_{Z(N)}\).
- Lemma 3.9, printed p. 1050 (PDF p. 10): (1) \(H\cap N=Z(H)\cap
  Z(N)\); (5), (3.9b) \(Z_G(Z(N))=NH\); (6) for a subgroup \(N'\) of
  \(N\) containing \(A\) with a genuine character \(\chi\), the
  \(G\)-orbit of \(\chi\) consists of the characters of \(N'\) that
  extend the restriction of \(\chi\) to \(Z_{N'}(G)\).
- Proof of Proposition 3.10, printed p. 1052 (PDF p. 12): "Recall that
  by Lemma 3.6 part 5, \(N\) acts transitively (by conjugation) on the
  set of characters of \(L\) extending \(\chi\psi\). Since
  \(\operatorname{Ind}_{LH}^G\tau[\theta]\simeq
  \operatorname{Ind}_{LH}^G(\tau[\theta]^g)=
  \operatorname{Ind}_{LH}^G\tau[\theta^g]\), \(g\in N\), we infer that
  up to a natural equivalence, \(\operatorname{LI}^{G,\chi}_{H,\psi}\)
  is independent of the choice of \(\theta\)."

Correspondence and differences:

- A character of \(L\) extends \(\chi\psi\) on
  \(Z(N)=(N\cap Z(G))(N\cap H)\) exactly when it agrees with \(\theta\)
  on \(Z(N)\); the hypothesis `hθθ'` is stated for the elements of \(L\)
  that commute with every element of \(N\), which are the elements of
  \(Z(N)\).
- Only transitivity of the action of \(N\) is proved; simplicity of
  the action of \(N/Z_N(L)\) is not used and not formalized here.
- The source's argument conjugates the induced representation by
  \(g\in N\). The proof here is derived instead from the two
  isomorphisms of Proposition 3.10 (1) in the module
  `Langlands.Covering.KazhdanPatterson.LagrangianInduction`: it
  identifies \(\operatorname{LI}_\theta\tau\) with
  \(\operatorname{LI}_{\theta'}\) of its \(\theta'\)-restriction and
  compares the \(\theta\)- and \(\theta'\)-restrictions through
  \(\pi(n^{-1})\).
- The isomorphism is constructed for each \(\tau\); its naturality in
  \(\tau\) (the source's natural equivalence) is not formalized. The
  independence of the choice of the Lagrangian subgroup \(L\) (the
  operators \(T_{L,L'}\) of the proof) is not formalized here.
- The groups carry no topology and the representations no smoothness
  condition. Induction is coinduction; \(LH\) has finite index in \(G\).
