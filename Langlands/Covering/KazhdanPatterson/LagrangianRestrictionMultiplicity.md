# Multiplicities in the restriction to H

This module formalizes part (3) of Proposition 3.10 of Kaplan, Lapid and
Zou (see Sources), with its multiplicity \(d\) and the number of
summands. Let \(G\) be a group and \(A\), \(H\), \(N\) subgroups of
\(G\) forming a special pair (`h : IsSpecialPair A H N`, module
`Langlands.Covering.KazhdanPatterson.SpecialPair`; \(G\) plays the role
of the source's covering group and \(A\) of the kernel of the
covering), with \(A\) central (`hAc : A ≤ center G`), finite and cyclic
(`[IsCyclic A] [Finite A]`). Let \(L\) be a subgroup of \(G\) with
\(A\le L\le N\) (`hAL`, `hLN`) that is Lagrangian in \(N\)
(`hLag : IsLagrangian (L.subgroupOf N)`, module
`Langlands.Covering.KazhdanPatterson.HeisenbergLagrangian`: its
centralizer in \(N\) is \(L\)), and let
\(\theta\colon L\to\mathbb C^\times\) be a character injective on \(A\)
(`hθ`; that is, \(\theta\) is genuine in the sense of §3.3 of the
source). Write \(Z(N)\) for the subgroup
`(centralizer (N : Set G)).subgroupOf L` of \(L\), that is
\(L\cap Z_G(N)\); read in \(G\) it is the centre of \(N\)
(`map_subtype_centralizer_subgroupOf`, module
`Langlands.Covering.KazhdanPatterson.LagrangianInductionMultiplicity`).
Let `ext` choose, for each character \(\chi\) of \(Z(N)\) that agrees
with \(\theta\) on \(L\cap Z(G)\), a character \(\operatorname{ext}\chi\)
of \(L\) extending \(\chi\) (`hext`); such extensions exist by
`exists_comp_centralizer_subtype_eq` of that module. Then for every
representation \(\pi\) of \(G\) on a complex vector space \(V\) that is
locally-\(\theta\) on \(Z_N(G)=N\cap Z(G)\), that is, every vector of
\(V\) is killed by a power, with an exponent common to all \(z\), of the
operators \(\pi(z)-\theta(z)\) for \(z\in N\cap Z(G)\)
(`hπ : IsLocallyCharacter π (N ⊓ center G).subtype (θ.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag)))`,
modules `Langlands.Covering.KazhdanPatterson.LocallyCharacterExtension`
and `Langlands.Covering.KazhdanPatterson.LagrangianInduction`, the latter
giving \(N\cap Z(G)\le L\)),
`restrictLagrangianRestrictionFinEquiv h hLN hLag θ hAc hAL hθ ext hext π hπ`
is an isomorphism of representations of \(H\)
\[
\operatorname{Res}^G_H\pi\;\simeq\;
\bigoplus_{\chi}\ \bigoplus_{i\in\{0,\dots,d-1\}}
\pi^{(\operatorname{ext}\chi)},
\qquad d=[N:L],
\]
where \(\chi\) runs over the characters of \(Z(N)\) that agree with
\(\theta\) on \(L\cap Z(G)\), and the summand is the Lagrangian
restriction `lagrangianRestriction h hLN hLag (ext χ) π` of the module
`Langlands.Covering.KazhdanPatterson.LagrangianInduction`: the subspace
\(\pi^{(\operatorname{ext}\chi)}\) of the vectors of \(V\) killed by a
power, with a common exponent, of the operators
\(\pi(y)-(\operatorname{ext}\chi)(y)\), \(y\in L\), on which \(H\) acts
through \(\pi\). By the module
`Langlands.Covering.KazhdanPatterson.LagrangianInductionMultiplicity`,
\(d=[L:Z(N)]\) (`IsSpecialPair.index_centralizer_subgroupOf_eq`), and
\([N:Z(N)]=d^2\) by the Library's `index_center_eq_sq` (module
`Langlands.Covering.KazhdanPatterson.HeisenbergLagrangian`) applied to
`h.isHeisenbergType hAc` and `hLag`. The number of characters \(\chi\)
is \([Z(N):Z_{Z(N)}(G)]=[N\cap H:Z_{N\cap H}(G)]\)
(`IsSpecialPair.card_centralizer_character_eqOn_center_eq`).

The left-hand side is `π.comp H.subtype`, the direct sums are Mathlib's
`Representation.directSum`, and the index type of the inner sum is
`Fin (L.subgroupOf N).index`. All representations are complex
representations of groups without topology, on arbitrary complex vector
spaces. The declarations whose statements involve direct sums indexed by
characters take decidable equality from classical logic
(`open scoped Classical`).

## Internal direct sums

- `directSumInternalEquiv ρ hp σ hσ`: let \(\rho\) be a representation of
  a group \(G\) on a complex vector space \(V\), \((p_i)_{i\in\iota}\) a
  family of subspaces of \(V\) with decidable equality on \(\iota\),
  such that \(V\) is their internal direct sum
  (`hp : DirectSum.IsInternal p`), and \(\sigma_i\) representations of
  \(G\) on \(p_i\) acting through \(\rho\)
  (`hσ : ∀ i g v, (σ i g v : V) = ρ g v`). Then the sum of the
  inclusions is an isomorphism
  \(\bigoplus_i\sigma_i\simeq\rho\) (Mathlib's
  `DirectSum.coeLinearMap`, bijective by `hp`).
  `directSumInternalEquiv_lof` records that it maps the summand
  \(v\in p_i\) to \(v\).

## Characters of L and of Z(N)

Here `h`, `hLN`, `hLag` and \(\theta\) are as in the opening paragraph;
\(A\) need not be central, finite or cyclic unless stated.

- `centerCharacterSigmaEquiv θ`: the characters \(\theta'\) of \(L\)
  agreeing with \(\theta\) on \(L\cap Z(G)\) correspond bijectively to
  the pairs \((\chi,\theta')\) of a character \(\chi\) of \(Z(N)\)
  agreeing with \(\theta\) on \(L\cap Z(G)\) and a character
  \(\theta'\) of \(L\) extending \(\chi\); the map sends \(\theta'\) to
  its restriction and itself. The inverse uses
  \(Z(G)\le Z_G(N)\).
- `locallyCharacterCompatible_center_of_isLocallyCharacter hLN hLag θ π hπ`:
  a representation \(\pi\) of \(G\) locally-\(\theta\) on
  \(N\cap Z(G)\) is locally-\(\theta\) on \(L\cap Z(G)\) in the sense of
  the Library's `LocallyCharacterCompatible L (center G) θ (π.comp (center G).subtype)`,
  because \(L\le N\).
- `injective_comp_inclusion_of_eqOn_center θ hAL hθ hAc hθ'`: for
  \(A\le L\) central and \(\theta\) injective on \(A\), a character
  \(\theta'\) of \(L\) agreeing with \(\theta\) on \(L\cap Z(G)\) is
  injective on \(A\).

Under the further hypotheses `hAc`, `[IsCyclic A]`, `[Finite A]`:

- `IsSpecialPair.finiteIndex_center_subgroupOf_of_le h hLN hAc`:
  \(L\cap Z(G)\) has finite index in \(L\). This is the Library's
  `finiteIndex_center_subgroupOf` (module
  `Langlands.Covering.KazhdanPatterson.SpecialPairDuality`, Lemma 3.9 (4)
  of the source) for \(M=L\), whose commutators with \(G\) lie in \(A\)
  (`IsSpecialPair.commutator_mem_of_le`) and whose centralizer has
  finite index (`IsSpecialPair.finiteIndex_centralizer`).
- `IsSpecialPair.isInternal_characterPart h hLN hLag θ hAc π hπ`: for
  \(\pi\) as in the opening paragraph, \(V\) is the internal direct sum
  of the parts \(\pi^{(\theta')}\) (the Library's `characterPart π L.subtype θ'`,
  module `Langlands.Covering.KazhdanPatterson.LocallyCharacterInduction`),
  \(\theta'\) running over the characters of \(L\) that agree with
  \(\theta\) on \(L\cap Z(G)\). Independence is the Library's
  `iSupIndep_characterPart` (the operators \(\pi(y)\), \(y\in L\),
  commute since \(L\) is commutative, `mul_comm_of_isLagrangian` of
  the module
  `Langlands.Covering.KazhdanPatterson.LagrangianInductionMultiplicity`);
  that the parts span \(V\) is the Library's
  `iSup_characterPart_eq_top` (module
  `Langlands.Covering.KazhdanPatterson.LocallyCharacterDecomposition`)
  for the subgroup \(Z(G)\), which \(L\) centralizes, with
  `locallyCharacterCompatible_center_of_isLocallyCharacter` and the
  previous item.
- `IsSpecialPair.card_centralizer_character_eqOn_center h hLN hLag θ hAc`:
  the number of characters of \(Z(N)\) that agree with \(\theta\) on
  \(L\cap Z(G)\) is
  `((center G).subgroupOf L).relIndex ((centralizer (N : Set G)).subgroupOf L)`,
  that is \([Z(N):Z(N)\cap Z(G)]\). They are the extensions to \(Z(N)\)
  of the restriction of \(\theta\) to \(Z(N)\cap Z(G)\), counted by
  `card_comp_subtype_eq_of_commute` (module
  `Langlands.Covering.KazhdanPatterson.LagrangianInductionMultiplicity`).
- `IsSpecialPair.card_centralizer_character_eqOn_center_eq h hLN hLag θ hAc`:
  this number equals `(center G).relIndex ((center N).map N.subtype)`,
  that is \([Z(N):Z_{Z(N)}(G)]\), and
  `(center G).relIndex (H ⊓ N)`, that is
  \([N\cap H:Z_{N\cap H}(G)]\). The first equality transports the
  relative index from \(L\) to \(G\) (Mathlib's
  `Subgroup.relIndex_subgroupOf`) and uses
  `map_subtype_centralizer_subgroupOf`; the second is the Library's
  `IsSpecialPair.index_sup_eq` (Lemma 3.9 (5), (3.9e), of the source),
  by which both relative indices equal \([G:NH]\).
- `IsSpecialPair.lagrangianRestrictionEquivOfEqOn h hLN hLag θ hAc hAL hθ hθ' hθ'' π`:
  if \(\theta'\) agrees with \(\theta\) on \(L\cap Z(G)\) (`hθ'`) and
  \(\theta''\) agrees with \(\theta'\) on \(Z(N)\) (`hθ''`), the
  Lagrangian restrictions \(\pi^{(\theta')}\) and \(\pi^{(\theta'')}\)
  are isomorphic representations of \(H\). By the Library's
  `IsSpecialPair.exists_conjCharacter_eq_iff_of_isLagrangian` (module
  `Langlands.Covering.KazhdanPatterson.LagrangianCharacterIndependence`,
  Lemma 3.6 (5) of the source; \(L\) is normal by the Library's
  `IsSpecialPair.normal_of_le`, module
  `Langlands.Covering.KazhdanPatterson.LocallyCharacterDecomposition`, and \(\theta'\) is injective on \(A\) by
  `injective_comp_inclusion_of_eqOn_center`), \(\theta''\) is the
  conjugate of \(\theta'\) by an element of \(N\); the isomorphism is the
  Library's `lagrangianRestrictionConjEquiv` for that element, given by
  an operator \(\pi(n)\) with \(n\in N\).

## The isomorphisms

- `restrictLagrangianRestrictionEquiv h hLN hLag θ hAc π hπ`: an
  isomorphism of representations of \(H\)
  \[
  \operatorname{Res}^G_H\pi\;\simeq\;\bigoplus_{\theta'}\pi^{(\theta')},
  \]
  the sum over the characters \(\theta'\) of \(L\) agreeing with
  \(\theta\) on \(L\cap Z(G)\). It is the inverse of
  `directSumInternalEquiv` for the decomposition
  `IsSpecialPair.isInternal_characterPart`; that \(H\) acts on each
  summand through \(\pi\) is the Library's
  `coe_lagrangianRestriction_apply` (module
  `Langlands.Covering.KazhdanPatterson.WellMatchedTransferProperties`).
  It needs neither `hAL` nor `hθ`.
- `restrictLagrangianRestrictionMultiplicityEquiv h hLN hLag θ hAc hAL hθ ext hext π hπ`:
  an isomorphism of representations of \(H\)
  \[
  \operatorname{Res}^G_H\pi\;\simeq\;
  \bigoplus_{\chi}\ \bigoplus_{\theta'\supseteq\chi}
  \pi^{(\operatorname{ext}\chi)},
  \]
  the inner sum running over the characters \(\theta'\) of \(L\)
  extending \(\chi\). It is the composite of
  `restrictLagrangianRestrictionEquiv`, the reindexing
  `directSumCongrLeftEquiv` along `centerCharacterSigmaEquiv`, on the
  summand of \((\chi,\theta')\) the isomorphism
  `IsSpecialPair.lagrangianRestrictionEquivOfEqOn`
  \(\pi^{(\theta')}\simeq\pi^{(\operatorname{ext}\chi)}\) (both
  characters extend \(\chi\)), assembled by `directSumEquivOfEquiv`,
  and `directSumSigmaEquiv`. The three direct-sum isomorphisms are those
  of the module
  `Langlands.Covering.KazhdanPatterson.LagrangianInductionMultiplicity`.
- `restrictLagrangianRestrictionFinEquiv h hLN hLag θ hAc hAL hθ ext hext π hπ`:
  the isomorphism of the opening paragraph, obtained from the previous
  one by reindexing each inner sum along an equivalence of the
  extensions of \(\chi\) with `Fin (L.subgroupOf N).index` (Mathlib's
  `Finite.equivFinOfCardEq`, with
  `IsSpecialPair.finite_comp_centralizer_subtype_eq` and
  `IsSpecialPair.card_comp_centralizer_subtype_eq`, by which a character
  of \(Z(N)\) has exactly \([N:L]\) extensions to \(L\); module
  `Langlands.Covering.KazhdanPatterson.LagrangianInductionMultiplicity`).

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Representation Theory 27 (2023),
1041–1087, [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659).

- Proposition 3.10, printed p. 1051 (PDF p. 11): "Assume that
  \((H,N)\) is a special pair in \(G\) with \([N:Z(N)]=d^2\),
  \(d\ge0\). Let \(\chi\) and \(\psi\) be consistent genuine characters
  of \(N\cap Z(G)=Z_N(G)\) and \(N\cap H\)". Part (3): "For any
  \(\pi\in M_\chi(G)\) we have a natural isomorphism
  \(\operatorname{Res}^G_H\pi\simeq d\cdot\bigoplus_{\psi'}
  \operatorname{LR}^{G,\chi}_{H,\psi'}\pi\), where \(\psi'\) ranges over
  the characters of \(N\cap H\) that are consistent with \(\chi\) (the
  number of which is \([N\cap H:Z_{N\cap H}(G)]=[Z(N):Z_N(G)]\)) and
  \(\operatorname{LR}^{G,\chi}_{H,\psi'}\) (“Lagrangian restriction”)
  is an inverse to \(\operatorname{LI}^{G,\chi}_{H,\psi'}\)."
- Proof of Proposition 3.10, printed p. 1052 (PDF p. 12): the functor
  is defined using a Lagrangian subgroup \(L\) of \(N\) and a character
  \(\theta\) of \(L\) that extends the character \(\chi\psi\) of
  \(Z(N)=(N\cap Z(G))(N\cap H)\); "by Lemma 3.6 part 5, \(N\) acts
  transitively (by conjugation) on the set of characters of \(L\)
  extending \(\chi\psi\)".
- Proof of Proposition 3.10, printed p. 1053 (PDF p. 13): "Part 3 is
  similar: an inverse \(\operatorname{LR}^{G,\chi}_{H,N}\) is given by
  \(\operatorname{Res}^{LH}_H(\operatorname{Res}^G_{LH}\pi)^{(\theta)}\)."
  The argument it refers to, for part (2), decomposes
  \(\operatorname{Ind}_H^G\tau\) over the characters of \(L\) extending
  \(\psi\), notes that up to isomorphism a summand depends only on the
  restriction of the character to \(Z(N)\), and concludes "since
  \(d=[L:Z(N)]\)".
- (2.3b), printed p. 1045 (PDF p. 5): for a finite index subgroup \(B\)
  of \(A\) normal in \(G\) and a character \(\psi\) of \(B\),
  "\(M_\psi(G)=\oplus_\chi M_\chi(G)\) where \(\chi\) ranges over the
  \(G\)-orbits of the characters of \(A\) that extend a character in the
  \(G\)-orbit of \(\psi\)".
- Lemma 3.9, printed p. 1050 (PDF p. 10): part (4), the groups
  \(G/Z_G(N')\) and \(N'/Z_{N'}(G)\) are finite for a subgroup \(N'\) of
  \(N\); part (5), "(3.9e) \(\operatorname{PD}(G/NH)\simeq
  Z(N)/Z_N(G)\simeq(N\cap H)/Z_{N\cap H}(G)\)".
- §3.3, printed p. 1049 (PDF p. 9), for an \(A\)-covering: "We say
  that a character \(\chi\) of \(H\) is genuine if its restriction to
  \(A\) is faithful."

Correspondence and differences:

- The proof of part (3) in the source is the one sentence quoted above;
  the module carries out the argument of part (2) for the restriction,
  as follows. `IsSpecialPair.isInternal_characterPart` is (2.3b) for the
  abelian group \(L\) and its finite index subgroup \(L\cap Z(G)\)
  (here \(L\cap Z(G)=N\cap Z(G)\), the Library's
  `inf_center_le_of_isLagrangian`), so that
  \(\operatorname{Res}^G_{L}\pi\) is the sum of the parts
  \(\pi^{(\theta')}\) for the characters \(\theta'\) of \(L\) extending
  the restriction of \(\theta\) to \(L\cap Z(G)\); each part is stable
  under \(H\), which centralizes \(L\).
  `restrictLagrangianRestrictionMultiplicityEquiv` groups the summands by
  the restriction of \(\theta'\) to \(Z(N)\), using that two characters
  of \(L\) with the same restriction to \(Z(N)\) are conjugate under
  \(N\) (Lemma 3.6 (5)). `restrictLagrangianRestrictionFinEquiv` is the
  statement of part (3) with \(d\) the number of extensions of a
  character of \(Z(N)\) to \(L\), which is \([N:L]=[L:Z(N)]\).
- Indexing of the sum. The source indexes by the characters \(\psi'\) of
  \(N\cap H\) consistent with \(\chi\), and the summand of \(\psi'\) is
  \((\operatorname{Res}^G_{LH}\pi)^{(\theta)}\) restricted to \(H\),
  with \(\theta\) extending the character \(\chi\psi'\) of \(Z(N)\). The
  module indexes by the characters \(\chi\) of \(Z(N)\) agreeing with
  \(\theta\) on \(L\cap Z(G)=N\cap Z(G)\); in the source's notation
  these are the characters \(\chi\psi'\). The passage between the two
  indexings, restriction from \(Z(N)\) to \(N\cap H\), is not in this
  module. The module counts the \(\chi\) as \([Z(N):Z_{Z(N)}(G)]\) and
  as \([N\cap H:Z_{N\cap H}(G)]\); the former is the source's
  \([Z(N):Z_N(G)]\) because \(Z_N(G)=N\cap Z(G)\le Z(N)\le N\).
- The character \(\chi\) of \(N\cap Z(G)\) does not appear separately:
  it is the restriction of \(\theta\) to \(N\cap Z(G)\), and
  \(\pi\in M_\chi(G)\) is `hπ`. The hypothesis `hθ`, that \(\theta\)
  is injective on \(A\), is genuineness of \(\theta\) in the sense of
  §3.3 of the source. Since \(A\le L\cap Z(G)\) (`hAL`, `hAc`), every
  character of \(L\) that agrees with \(\theta\) on \(L\cap Z(G)\) is
  genuine as well (`injective_comp_inclusion_of_eqOn_center`). The summand \(\pi^{(\operatorname{ext}\chi)}\) is the
  \(\operatorname{ext}\chi\)-part of \(\pi\) along \(L\) itself; the
  source takes the part of \(\operatorname{Res}^G_{LH}\pi\), which has
  the same underlying space.
- The module works with abstract groups, without topology, and with
  complex representations on arbitrary vector spaces, without a
  smoothness condition.
- The isomorphisms are stated for each \(\pi\); their naturality in
  \(\pi\), and the statement that the Lagrangian restriction is an
  inverse to the Lagrangian induction, are not in this module. The
  extensions \(\operatorname{ext}\chi\) are a hypothesis of the
  isomorphisms, where the source takes any extension.
- That \(L\cap Z(G)\) has finite index in \(L\) is derived here from
  Lemma 3.9 (4) of the source, applied to \(N'=L\).
