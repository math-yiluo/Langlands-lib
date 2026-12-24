# The glued evaluation on the normalized cameral cover of a formal disc

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §4.8, pp. 67–68, compares the regular centralizer `J_a` of a Hitchin
parameter `a` with its finite type Néron model `J♭_a`, the Weyl-fixed part of
the torus induced from the normalized cameral curve, by a homomorphism
`J_a → J♭_a` whose restriction to each formal disc is the local comparison of
the centralizer with the normalized cameral torus. In the Library the global
map is built from a torus evaluation (`TorusEvaluation`, module
`Langlands.Ngo.Hitchin.TorusEvaluation`), and the evaluation used on the
twisted Hitchin base is the glued evaluation `AdaptedFrames.evaluation` of an
adapted family of line frames (module `Langlands.Ngo.Hitchin.TwistedTorusEvaluation`).
A point of `J♭_a` over an algebra test of a disc is an equivariant character of
the pulled back cover algebra, and a point of the centralizer gives such a
character through `TorusEvaluation.coverValue` (module
`Langlands.Ngo.Hitchin.TorusEvaluationCover`).

This module computes that character after restriction along a map `fN` from
the normalized cameral cover of a formal disc: it is the comparison
`DiscChart.comparison` of the disc centralizer with the fixed Weil group of the
cameral algebra of the disc (module `Langlands.Ngo.Hitchin.CameralDiscChart`),
followed by the normalization map. This is `AdaptedFrames.coverValue_disc`.
Its definitions are auxiliary tests, frames and ring maps; its theorems are
identities between evaluations.

Throughout, `ν : Z ⟶ (splitCameralCover X P π a).left` is a scheme over the
split cameral cover and `pν := ν ≫ (splitCameralCover X P π a).hom` its map to
the curve.

## Restriction along a map from an affine scheme

- `tensorSections_restrict p b₀ f hf A' k hk₁ hk₂ z`: for an affine map
  `p : Z ⟶ Y`, a point `b₀ : Spec R ⟶ Y`, a map `f : Spec B' ⟶ Z` over `b₀`
  (`hf`) and a map `k : Spec (B' ⊗[R] A') ⟶ pullback (algebraTest b₀ A').hom p`
  whose first projection is `Spec` of `A' → B' ⊗ A'` (`hk₁`) and whose second
  projection is `Spec` of `B' → B' ⊗ A'` followed by `f` (`hk₂`), the map
  `coverRestrict p b₀ f hf ⊗ id` sends `tensorSections (isPullback_cover p b₀) A' z`
  to the global section `k.appTop z`, read in `B' ⊗ A'` through
  `Scheme.ΓSpecIso`. The proof shows that the spectrum of
  `coverRestrict ⊗ id` followed by `tensorIso` is `k`, on both projections
  (`tensorIso_hom_fst`, `tensorIso_hom_snd`, `coverRestrict_spec`), and takes
  global sections with `Scheme.ΓSpecIso_naturality`.

## The test given by a map from an affine scheme (namespace `TorusEvaluation`)

Let `fN : Spec B' ⟶ Z` lie over a point `b₀ : Spec R' ⟶ (family X A).left`
(`hfN : fN ≫ pν = Spec (algebraMap R' B') ≫ b₀`) and let `A'` be an
`R'`-algebra.

- `normalTest ν fN A'`: `Spec (B' ⊗[R'] A')` as a test over the curve, through
  `Spec B'`, `fN` and `pν`.
- `normalLift ν fN A' : normalTest ν fN A' ⟶ Over.mk pν`, the map `Spec` of
  `B' → B' ⊗ A'` followed by `fN`.
- `normalFrame ν fN A'` (the entry): the regular frame of the cameral cover
  over `normalTest ν fN A'` given by the lift `normalLift ν fN A'`
  (`RegularTorusFrame.ofLift`).
- `normalPoint ν b₀ fN hfN A' : normalTest ν fN A' ⟶ algebraTest b₀ A'`, the
  map `Spec` of `A' → B' ⊗ A'`.
- `normalHom ν b₀ fN hfN A' : normalTest ν fN A' ⟶ coverTest ν (algebraTest b₀ A')`,
  the map to the base change of the algebra test to `ν` given by `normalPoint`
  and `normalLift`.
- `coverValue_normal ev ν b₀ fN hfN A' x m`: for a point
  `x : algebraTest b₀ A' ⟶ (centralizer X J₀ a).X`, the map
  `coverRestrict pν b₀ fN hfN ⊗ id` sends the cover character
  `tensorSections _ A' (coverValue ev ν (algebraTest b₀ A') x m)` to the
  evaluation `ev.ev (normalFrame ν fN A') (normalPoint ν b₀ fN hfN A' ≫ x) m`,
  read in `B' ⊗ A'`. The proof applies `tensorSections_restrict` with
  `k := normalHom`, then the naturality `ev.natural` of the evaluation along
  `normalHom`, which restricts the tautological frame `coverFrame` to
  `normalFrame` (`RegularTorusFrame.ofLift_restrict`).

## Glued evaluations inside one open (namespace `AdaptedFrames`)

For an adapted family `Fr` of line frames on the opens `W i`:

- `chosen_eq_frameAt Fr i hi hU`: on an admissible test inside `W i`, either
  the test lies in the regular open or the chosen frame is the frame of `W i`.
  The opens `W i` meet only inside the regular open (`Fr.disjoint`).
- `evaluation_ev_of_subset s E D u h he hd ht hs W F g i hi`: on a test inside
  `W i`, the glued evaluation in a frame `F` is `framedTop` in the line frame of
  `W i`, restricted to the test. Proof: the defining property `globalHom_spec`
  of the glued evaluation, then `chosen_eq_frameAt`; in the regular case the
  value does not depend on the line frame (`framedTop_congr_regular`).

## On a formal disc

Here `d : FormalDisc X t` is a formal disc of the curve, `d.map` its map to the
curve, `f₀ : Over.mk d.toCurve ⟶ P` a lift of the disc to the cover `P`, and
`s := ρ.F.map f₀.op sP` (`hsf`) the induced section of the torsor on the disc.

- `AdaptedFrames.discLineFrame E D d Fr i hdi`: the line frame of `W i`
  restricted to the disc, when the disc lies in `W i` (`hdi`).
- `AdaptedFrames.restrict_frameAt_eq_testFrame E D d Fr i hdi L q hi`: on a test
  `V` over an algebra test `Spec L` of the disc, the frame of `W i` restricted
  to `V` is `DiscChart.testFrame` of the disc line frame.
- `AdaptedFrames.evaluation_disc E D h d sP f₀ s hsf u Fr a₀ he hd ht hs W i hdi
  hp hr L x q F hw χ`: when the frame `s` puts the disc point of the base at the
  arc `a₀` (`hp`), the glued evaluation at a point of the disc centralizer, on a
  test `q : V ⟶ Spec L` in a frame `F` lying over `f₀` (`hw`), is the root
  comparison `DiscChart.rootComparison` at the point, mapped by the test
  isomorphism `Cameral.AffineChart.testIso` and read through the joint
  evaluation `Cameral.FixedChart.joint` of the cameral frame
  `DiscChart.discFrame`. Proof: `evaluation_ev_of_subset`, then
  `restrict_frameAt_eq_testFrame` and `DiscChart.framedTop_disc` (module
  `Langlands.Ngo.Hitchin.CameralDiscValue`).

Let now `a₀ : toralInvariants k R →ₐ[k] PowerSeries K` be an arc,
`B' := Local.normalizedCameral (Local.extendArc a₀)` the normalized cameral
algebra of the disc, and `fN : Spec B' ⟶ Z` a map over the disc.

- `DiscChart.tensor_projection L`, `DiscChart.leftInclusion L B'`,
  `DiscChart.rightInclusion L B'`: the two inclusions `B' → B' ⊗ L ← L` as maps
  of commutative rings, and the agreement of the two projections from
  `Spec (B' ⊗ L)` to the disc.
- `DiscChart.normalization_projection a₀`: the normalization
  `Local.cameralNormalizationMap` followed by the projection of the cameral
  cover to the disc is the structure map of `Spec B'`;
  `DiscChart.normal_tensor_projection a₀ L` combines it with
  `tensor_projection`.
- `DiscChart.normalFrame_w E D d f₀ a₀ ν fN hfN L hsnd`: if `fN` followed by
  the second projection of the split cameral cover to `P` is the normalization
  followed by the disc projection and `f₀` (`hsnd`), then the frame
  `normalFrame ν fN L` lies over `f₀`.
- `DiscChart.normalG E D d a₀ ν fN hfN L` (with its square `normalG_w`): the map
  from `normalTest ν fN L` to the cameral cover of the disc, `Spec` of
  `B' → B' ⊗ L` followed by the normalization. `normalG_proj` says it lies over
  `normalPoint`; `normalG_toral y hfst` says that the toral point of
  `normalFrame ν fN L` is `normalG` followed by a point `y` of the twisted
  space over the cameral cover of the disc, when `fN` followed by the first
  projection and the cameral lift is the normalization followed by `y` (`hfst`).
- `DiscChart.normalToral a₀ L`: the ring map `b ↦ (1 ⊗ b) ⊗ 1` from
  `toralAlgebra k M` to `B' ⊗ L`, through the change of coefficients
  `toralScalarMap k K M` and `Local.normalizationMap`.
- `DiscChart.joint_normal E D d sP f₀ s hsf a₀ ν fN hfN L r hp y hy hfst hsnd w`:
  if `y` is the tautological point `DiscCover.splitLift` of the cameral cover in
  the line frame `r` and the section `s` (`hy`), then for every `w` in the cover
  ring of the parameter test, the joint evaluation of the cameral frame
  `discFrame` of `normalFrame ν fN L` at the image of `w` under the test
  isomorphism, read in `B' ⊗ L`, is
  `(normalizationMap ⊗ id) ((discCoverMap a₀ ⊗ id) (tensorEquiv.symm w))`.
  Proof: induction on `w`. For `w = b ⊗ t'`, `DiscChart.joint_discFrame_tmul`
  (module `CameralDiscValue`) with `G := normalG` writes the left side as a
  product of two global sections. On the spectrum of a ring map, `coord` gives
  that map ([`Cameral.AffineChart.spec_coord`](../Local/AffineRootChart.md)).
  With `hy` and `Cameral.FixedChart.coord_pre` this gives `normalToral a₀ L b`
  for the first section and `1 ⊗ t'` for the second. On the right side
  `AffineWeil.BaseChange.tensorEquiv_tmul`, the value
  `discCoverMap a₀ (1 ⊗ b) = 1 ⊗ toralScalarMap k K M b` and
  `Algebra.TensorProduct.tmul_mul_tmul` give the same element.
- `AdaptedFrames.coverValue_disc E D h d sP f₀ s hsf u Fr a₀ ν fN hfN L he hd ht
  hs W hg i hdi hp hr y hy hfst hsnd x χ`: with `r := discLineFrame E D d Fr i hdi`
  and the hypotheses above, the map `coverRestrict pν d.map fN hfN ⊗ id` sends
  the cover character of the glued evaluation at the point
  `baseChangePointsEquiv d.map _ _ x` of the centralizer, at `χ`, to
  `(normalizationMap ⊗ id)` of the value at `χ` of
  `DiscChart.comparison E D h a d r s a₀ hg hp hr` at `x`. Proof:
  `coverValue_normal`, then `evaluation_disc` with `q := normalPoint` and
  `F := normalFrame`, then `joint_normal` at the value of the root comparison;
  `DiscChart.comparison` is the root comparison followed by
  `FixedWeil.baseIso` and `Local.discCoverIso`, whose values are
  `tensorEquiv.symm` and `discCoverMap a₀ ⊗ id`, so the two sides agree by
  definition.

The hypotheses `hfst` and `hsnd` are the two relations that the normalization
of the cameral cover of a disc satisfies in `DiscNormalizationStatement`
(module `Langlands.Ngo.Hitchin.DiscNormalization`), and `hy` is the property of
the point given by `DeltaCodimension.DiscCover.framed_square_point`.
