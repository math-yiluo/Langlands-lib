# Genuine principal series of covers of `GL_r` over isomorphic fields

This module is an internal tool for transporting statements about the
Kazhdan–Patterson covers of `GL_r` along a ring isomorphism of local fields. Its
statements are formal consequences of the definitions in
`Langlands.Covering.KazhdanPatterson` (inducing data, genuine principal series,
standard intertwining integrals) and of the transport lemmas of
`Langlands.Covering.KazhdanPatterson.CoverRingEquivTransport` and
`Langlands.Representation.Induction.SmoothModuleTransport`; no source is cited
for them.

Throughout, `e : F ≃+* F'` is a ring isomorphism of nonarchimedean local fields,
`σ` and `σ'` are central two-cocycles of `GL_r(F)` and `GL_r(F')` with values in
the `n`-th roots of unity, and `Φ : σ.Extension ≃* σ'.Extension` is a group
isomorphism of the covers lying over `GL_r(e)`: `projection σ' (Φ x)` is the
matrix `projection σ x` with `e` applied to its entries (`hΦ`). The covers carry
the topologies of local splitting data `D` and `D'`, and `ε`, `ε'` are faithful
characters of the roots of unity.

## A general lemma

- `isMaximalCommutative_comap_mulEquiv`: the preimage of a maximal commutative
  subgroup under a group isomorphism is maximal commutative, by comparing
  centralizers.

## Inducing data

- `coverContinuousEquiv Φ hcont hcont'` is `Φ` as an isomorphism of topological
  groups, given continuity of `Φ` and of its inverse for the topologies of `D`
  and `D'`.
- `KPPrincipalSeriesCharacter.Corresponds e Φ hΦ P P'`: inducing data `P` at `F`
  and `P'` at `F'` correspond when the restriction `leviPreimageEquiv e Φ hΦ` of
  `Φ` to the preimages of the diagonal torus carries the inducing subgroup of `P`
  onto that of `P'` and `P'.character (Φ x) = P.character x`.
- `KPPrincipalSeriesCharacter.comap e Φ hΦ μ hΦinl hcont hε P'` pulls inducing
  data at `F'` back to `F`: the subgroup is the preimage under
  `leviPreimageEquiv e Φ hΦ` and the character is the composite. Maximal
  commutativity comes from the general lemma above, continuity from `hcont`, and
  genuineness from two compatibilities: `Φ (inl σ a) = inl σ' (μ a)` for an
  isomorphism `μ` of the groups of roots of unity (`hΦinl`) and
  `ε' (μ a) = ε a` (`hε`). `corresponds_comap` states that the pullback
  corresponds to `P'`.
- `leviPreimageEquiv_torusPermutationConj` and `Corresponds.weylTwist`: if
  `g` and `g'` lift the same permutation matrix and `Φ g = g'`, then `Φ`
  intertwines conjugation by `g` and by `g'` on the torus preimages, and the
  Weyl twists `P.weylTwist hg` and `P'.weylTwist hg'` correspond again.
- `Corresponds.subgroupEquiv` is the restriction of `Φ` to the corresponding
  inducing subgroups.

## Principal series

- `leviContinuousEquiv` is the restriction of `Φ` to the Levi factors of the
  lifted Borel subgroups (`kpParabolicTriple σ D hn (singletons r)` and its
  analogue at `F'`), as an isomorphism of topological groups, by
  `map_mem_kpParabolicTriple_M_iff`.
- `Corresponds.torusTransport` identifies the torus representations: it is
  `Induction.transportSmoothInducedEquiv` applied to `leviContinuousEquiv`, the
  subgroup isomorphism and the identity of `ℂ`; the characters agree by
  `Corresponds.character_eq`.
- `Corresponds.principalSeriesTransport` is an isomorphism of representations of
  the cover at `F` from the genuine principal series of `P'`, made an action
  through `Φ`, to the genuine principal series of `P`. It is
  `Triple.trivialNormalizedInductionTransport` for the lifted Borel triples,
  which correspond under `Φ` by the membership lemmas of
  `CoverRingEquivTransport`, with inducing modules identified by
  `Corresponds.torusTransport`.
- `Corresponds.scalarValue_principalSeriesTransport`: the scalar value of the
  image of `f'` at `x` is the scalar value of `f'` at `Φ x`, since the transport
  evaluates `f'` at `Φ x` and the torus identification fixes the value at the
  identity.

## Intertwining operators

Let `g` lift the permutation matrix of `w` at `F`, `g'` lift it at `F'`, and
`Φ g = g'`.

- `Corresponds.intertwinerTransport` sends an intertwiner `I'` from the principal
  series of `P'` to that of its Weyl twist to the intertwiner at `F` obtained by
  composing the inverse principal series isomorphism of `P`, then `I'`, then the
  principal series isomorphism of the Weyl twist of `P`.
  `Corresponds.scalarValue_intertwinerTransport` gives its scalar values.
- `intertwiningSubgroupEquiv` restricts `Φ` to the lifted radical intersections
  `kpIntertwiningSubgroup σ D hn g` and `kpIntertwiningSubgroup σ' D' hn' g'`
  (an isomorphism of topological groups, by
  `map_mem_kpIntertwiningSubgroup_iff`).
- `intertwiningMeasureComap` pushes a measure `μ'` on the subgroup at `F'`
  forward along the inverse of `intertwiningSubgroupEquiv`;
  `isHaarMeasure_intertwiningMeasureComap` states that a Haar measure goes to a
  Haar measure.
- `Corresponds.hasKPIntertwiningIntegral_intertwinerTransport`: if `I'` is given
  by the standard integral for `μ'`, then the transported intertwiner is given
  by the standard integral for the pulled-back measure. The integrand at `F`
  composed with the measurable equivalence underlying the subgroup isomorphism
  is the integrand at `F'`, so integrability and the value of the integral
  transfer by `integrable_map_equiv` and `integral_map_equiv`.
