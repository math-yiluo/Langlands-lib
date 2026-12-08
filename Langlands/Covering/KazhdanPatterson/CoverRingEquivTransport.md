# Covers of `GL_r` over isomorphic fields: groups and topologies

This module is an internal tool. It transports the group-theoretic and
topological structures attached to a central extension of `GL_r(F)` along a
group isomorphism lying over `GL_r(e)` for a ring isomorphism `e : F ≃+* F'`.
The fields may lie in different universes. All statements are formal
consequences of the definitions in
`Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerExistenceStatement`,
`Langlands.Covering.KazhdanPatterson.KPIntertwiningCoordinates` and their
imports; no source is cited for them.

## Pulling back an open local splitting

Let `π : E →* G` and `π' : E' →* G'` be group homomorphisms into topological
groups, `θ : G ≃ₜ* G'`, and `Φ : E ≃* E'` with `π' (Φ x) = θ (π x)`. For an open
local splitting `D'` of `π'` (in the sense of `LocalSplitData`):

- `LocalSplitData.comap Φ θ hΦ D'` is the open local splitting of `π` whose base
  is the preimage `θ⁻¹(D'.base)` and whose lift is `Φ⁻¹ ∘ D'.lift ∘ θ`
  (`comap_lift`). The conjugation condition is transported through `Φ`, using
  that the restriction `comapBaseHom` of `θ` to the bases is continuous and has
  the continuous inverse `comapBaseInv`.
- `continuous_comap` and `continuous_comap_symm`: when `G` and `G'` are
  topological groups, `Φ` and `Φ⁻¹` are continuous for the topologies defined by
  `comap Φ θ hΦ D'` and `D'`. Both are group homomorphisms, so continuity at `1`
  suffices, and the neighbourhood filters of `1` are the images of those of the
  bases under the lifts.
- `comapContinuousMulEquiv` packages `Φ` as an isomorphism of topological
  groups for these two topologies.

## `GL_r` of a ring isomorphism

For `e : F ≃+* F'`:

- `generalLinearRingEquiv e : GL_r(F) ≃* GL_r(F')` applies `e` entrywise
  (`generalLinearRingEquiv_apply`, `generalLinearRingEquiv_eq_map`); its inverse
  is `generalLinearRingEquiv e.symm` (`generalLinearRingEquiv_symm`).
- It sends the diagonal matrix of units `t` to the diagonal matrix of
  `e ∘ t` (`generalLinearRingEquiv_diagonalUnits`) and fixes permutation
  matrices (`generalLinearRingEquiv_permutation`).
- For the block shape `singletons r` (the standard Borel subgroup, its diagonal
  Levi subgroup, its upper unipotent radical and the opposite lower unipotent
  radical), and for the group `upperUnipotent` of upper unitriangular matrices,
  `generalLinearRingEquiv e g` lies in the subgroup over `F'` exactly when `g`
  lies in the subgroup over `F`: `generalLinearRingEquiv_mem_parabolic_iff`,
  `generalLinearRingEquiv_mem_leviSubgroup_iff`,
  `generalLinearRingEquiv_mem_upperUnipotent_iff`,
  `generalLinearRingEquiv_mem_unipotentSubgroup_iff` and
  `generalLinearRingEquiv_mem_oppositeUnipotentSubgroup_iff`. Each is checked on
  matrix entries, since `e` preserves and reflects `0` and `1`; the Levi case
  uses that the Levi subgroup of `singletons r` consists of the diagonal
  matrices.
- `generalLinearContinuousEquiv e he he'` is `generalLinearRingEquiv e` as an
  isomorphism of topological groups when `e` and `e⁻¹` are continuous.

## Unique splittings

Let `q : W →* GL_r(F)`, `q' : W' →* GL_r(F')` and `Φ : W ≃* W'` with
`q' (Φ x) = GL_r(e) (q x)`, and let subgroups `S ≤ GL_r(F)` and `S' ≤ GL_r(F')`
correspond under `GL_r(e)`. If `q'` has a unique splitting over `S'`, then:

- `splitting_transport`: `Φ` carries any splitting `s` of `q` over `S` to it,
  `Φ (s a) = s' (GL_r(e) a)`, because `Φ ∘ s ∘ GL_r(e)⁻¹` is a splitting over `S'`.
- `mem_range_splitting_iff`: `Φ x` lies in the range of the unique splitting over
  `S'` exactly when `x` lies in the range of `s`.

## Kazhdan–Patterson covers

Now let `σ` and `σ'` be central `2`-cocycles of `GL_r(F)` and `GL_r(F')` with
values in the `n`-th roots of unity, and `Φ : σ.Extension ≃* σ'.Extension` an
isomorphism lying over `GL_r(e)`.

- `map_mem_leviPreimage_iff` and `leviPreimageEquiv`: `Φ` matches the preimages
  of the diagonal torus and restricts to an isomorphism between them
  (`leviPreimageEquiv_apply`, `leviPreimageEquiv_symm_apply`).

For local fields `F`, `F'`, open local splittings `D` and `D'` of the two
projections and `n` invertible in both fields:

- `map_mem_kpParabolicTriple_M_iff`, `map_mem_kpParabolicTriple_P_iff` and
  `map_mem_kpParabolicTriple_U_iff`: `Φ x` lies in the Levi factor, the
  parabolic subgroup or the radical of `kpParabolicTriple σ' D' hn' (singletons r)`
  exactly when `x` lies in the corresponding subgroup of
  `kpParabolicTriple σ D hn (singletons r)`. The radicals are the ranges of the
  unique splittings over the unipotent radicals (`blockUnipotentSplitting`), so
  the last statement is `mem_range_splitting_iff`.
- `map_mem_kpOppositeParabolicTriple_U_iff`: the same for the lifted opposite
  radicals of `kpOppositeParabolicTriple`, the ranges of the unique splittings
  `oppositeBlockUnipotentSplitting`.
- `map_mem_kpIntertwiningSubgroup_iff`: `Φ x` lies in
  `kpIntertwiningSubgroup σ' D' hn' (Φ g)` exactly when `x` lies in
  `kpIntertwiningSubgroup σ D hn g`; both conditions of that subgroup (membership
  in the radical and of the conjugate `g⁻¹ x g` in the opposite radical)
  correspond.

The membership statements do not depend on `D` and `D'`: the subgroups of the
triples are defined without the topology.
