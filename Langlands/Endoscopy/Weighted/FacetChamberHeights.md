# Heights of nested rational parabolics in the fixed apartment

Module `Langlands.Endoscopy.Weighted.FacetChamberHeights`.

The chamber dictionary `Langlands.Endoscopy.Weighted.Facet.FaceChamberStatement` of
`Langlands.Endoscopy.Weighted.FacetWeightSplitReduction` asks for each rational parabolic `J` of
inherited data `Y` the face data `J.FaceData c` (`Inherited.Parabolic.FaceData`). It has four
fields. The first three, which are about faces, Levi roots and chambers, are proved in
`Langlands.Endoscopy.Weighted.FacetChamberDictionary`. This module proves the fourth field,
`height`. If a rational parabolic `P` with Levi `M` lies in `J.Q`, then the height vector of
`J.Q` and that of `P` differ by a vector orthogonal to the flat of the Levi roots `T` of `J`.
It then puts all four fields together for the chamber map `Y.chamberMap`. This is the
compatibility of heights with the inclusion `𝔞_Q ⊂ 𝔞_P` of Arthur (Arthur, *The trace formula
in invariant form*, Ann. of Math. 114 (1981), §1–2). For `P ⊆ Q`, `H_Q(g)` is the projection of
`H_P(g)` to `𝔞_Q`.

## Nested rational parabolics (namespace `LocalParabolic`)

Here `P : LocalParabolic B i` has Levi `M` (inclusion `i : M ⟶ G`) and
`Q : LocalParabolic B l` has Levi `L` (inclusion `l : L ⟶ G`). Also `j : M ⟶ L` satisfies
`hj : j ≫ l = i`.

- `exists_hom_of_range_le P Q hj h`: if `range P.p ≤ range Q.p`, then there is
  `φ : P.P ⟶ Q.P` with `φ ≫ Q.p = P.p` and `P.l ≫ φ = j ≫ Q.l`. The morphism `φ` comes from
  `SubgroupFunctor.exists_factor_of_range_le`, since both parabolics are closed immersions and
  hence monomorphisms. The second identity follows after composing with the monomorphism
  `Q.p`, using `P.inclusion`, `Q.inclusion` and `hj`.
- `retract_comp_character_of_le P Q φ hφ χ`: for a character `χ` of `L`,
  `(P.retract ≫ j) ≫ χ = (φ ≫ Q.retract) ≫ χ` on `P.P`. Both sides are homomorphisms to the
  split torus `Gm`. By `hom_eq_to_splitTorus_of_levi`, such homomorphisms are determined by
  their restriction to the Levi `M`, because the unipotent radical of `P` has no nontrivial
  map to a split torus. On `M` both sides restrict to `j ≫ χ`, by `P.retract_spec`, `hφ` and
  `Q.retract_spec`.
- `height_apply_of_range_le P Q hj h g χ`: `Q.height g χ = P.height g (characterRestrict j χ)`.
  The covering of `G(F)` by `P(F)·K` writes `g = p k` with `p = P.p b` and `k` integral.
  Then `g = Q.p (φ b) · k` as well. The heights are computed at `b` and at `φ b` by
  `LocalParabolic.height_eq`. The two valuations agree by the previous point. The helper
  lemma `valuationHeight_map_apply` (`valuationHeight` is natural in the group, by
  `Plancherel.rationalCharacterValuation_characterRestrict`) moves the characters between
  the groups.

## Restricting a transport (namespace `Facet.Transport`)

- `restrictTo t h hT : Transport T k` (definition): a transport `t : Transport R k` restricted
  to a subset `T ⊆ R` that is stable under all index permutations `t.index τ`. It keeps the
  same weights and restricts the index permutations, roots, shifts and residues. The index
  permutation of `T` is the bijection induced by an injective self-map of the finite set `T`.
- `restricts_restrictTo`: `t.Restricts (t.restrictTo h hT) h`.

## Levi roots of a rational parabolic (namespace `Facet.Chart`)

For a chart `C` realizing `t`, a restriction `hl : C.Restricts L h l` and a rational parabolic
`Q` with Levi `L`:

- `Restricts.pairing_weight ht hl Q τ χ`: the integral pairing `hl.pairing Q` of
  `Langlands.Endoscopy.Weighted.FacetChamberDictionary` is invariant under the transport. Its
  cocharacter lies in the apartment of `C` (`InApartment.weight_transport`).
- `Restricts.index_mem ht hl Q τ a ha`: the Levi roots `T` are stable under the index
  permutations of `t`. A root of `R` lies in `T` exactly when the pairing vanishes on it
  (`Restricts.pairing_root_eq_zero_iff`). The pairing takes the same value on `root a` and
  on `root (t.index τ a) = t.weight τ (root a)`.

## Heights of a rational parabolic of `Y` (namespace `Facet.Inherited.Parabolic`)

Fix `J : Y.Parabolic T q`.

- `transport J : Transport T k` (definition): `t.restrictTo J.sub _`, which is the transport
  restricted to the Levi roots of `J`. The roots are stable by `Restricts.index_mem` for
  `J.restricts` and `J.Q`. `restricts_transport J` records `t.Restricts J.transport J.sub`.
- `heightVector_eq_projection J he b g`: for an invariant `e` (`he : t.Invariant e`) and a
  chamber `b : J.Chambers` of `J`, the height vector `J.heightVector g` (in `t.flat e T`) is
  the orthogonal projection to `t.flat e T` of the height vector of the `b`-th rational
  parabolic with Levi `M`, namely `(ofBijective (Y.M.eval t e) Y.height).symm (height g)`.
  `J.height` makes `J.L.eval t e` injective, so it is enough to compare the two evaluations
  on each character `χ` of the Levi `J.L`. On the left side, `J.eval_heightVector` gives
  `J.Q.height g χ`. On the right side, `Chart.eval_projection` (from
  `Langlands.Endoscopy.Weighted.FacetProjection`, applied with `restricts_transport`) gives
  the vector paired with the restriction of `χ`. `height_apply_of_range_le`, applied with
  `J.inclusion` and the inclusion `b.property` of the chamber in `J.Q`, turns `J.Q.height g χ`
  into the height of the `b`-th parabolic on `characterRestrict J.j χ`. `J.retains.character`
  identifies the two restrictions of `χ`. The value of the height vector of the `b`-th
  parabolic on the restriction then comes back by `apply_symm_apply`.
- `heightVector_sub_mem J he b g`: the difference of the two height vectors lies in
  `(t.flat e T)ᗮ`. This is the `height` field of `Inherited.Parabolic.FaceData`. It follows
  from the previous point, because a vector minus its orthogonal projection lies in the
  orthogonal complement (`Submodule.sub_starProjection_mem_orthogonal`).
- `faceData J c hc he`: for a bijection
  `c : Fin (Y.parabolics.n + 1) ≃ GMFamily.parabolics (t.rootVectors e R) (t.inside e S)`
  with `c b = Y.chamberMap b` for every `b`, and an invariant `e`, every rational parabolic
  `J` has the face data `J.FaceData c`. The fields are `Parabolic.rootVectors_mem_faces`,
  `Parabolic.leviRoots_rootVectors` and `Parabolic.range_le_iff` (all from
  `Langlands.Endoscopy.Weighted.FacetChamberDictionary`, the last one rewritten with `hc b`),
  together with `heightVector_sub_mem`.

This module does not show that the chamber map is surjective. It also does not prove that
the negative chamber heights are positive. The other parts of `FaceChamberStatement` need
both facts.
