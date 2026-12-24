# Characters of a torus evaluation on a cover of the curve

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §4.8, pp. 67–68, compares the regular centralizer `J_a` of a Hitchin
parameter `a` with its finite type Néron model `J♭_a`, the Weyl-fixed part of
the torus induced from the normalized cameral curve. In the Library the map
`J_a → J♭_a` is `SplitComponent.fixedMap` (module
`Langlands.Ngo.Hitchin.ComponentFixedMap`), built from a torus evaluation `ev`
(`TorusEvaluation`, module `Langlands.Ngo.Hitchin.TorusEvaluation`), which
evaluates a point of the centralizer in every regular frame of the cameral
cover. On a formal disc, the points of `J♭_a` are described by equivariant
characters of the pulled back cover algebra (`coverFixedPointIso`, module
`Langlands.Ngo.Hitchin.CoverAlgebra`). This module reads a point of the
centralizer over an algebra test of a disc as such a character, on the whole
pulled back split cameral cover and on its marked component, and shows that
the two agree. Its definitions are auxiliary tests, frames and characters; its
theorems are identities between evaluations.

Throughout, `ν : Z ⟶ (splitCameralCover X P π a).left` is a scheme over the
split cameral cover, `pν := ν ≫ (splitCameralCover X P π a).hom` its map to the
curve, and `V` a test over the curve.

## Restriction of cover algebras

For an affine map `p : Z ⟶ Y`, a point `b₀ : Spec R ⟶ Y` and an `R`-algebra
`B'`, `coverRestrict p b₀ f hf : coverAlgebra p b₀ →ₐ[R] B'` (module
`CoverAlgebra`) restricts functions along a map `f : Spec B' ⟶ Z` over `b₀`.

- `coverRestrict_spec p b₀ f hf`: the spectrum of `coverRestrict p b₀ f hf`
  followed by `coverMap p b₀` is `f`.
- `tensorSections_coverRestrict p b₀ p' incl A' hf k hk₁ hk₂ z`: let
  `incl : Z' ⟶ Z` be a map with `p'` affine, and let
  `k : pullback (algebraTest b₀ A').hom p' ⟶ pullback (algebraTest b₀ A').hom p`
  be a map commuting with the first projections and with the second
  projections followed by `incl`. Then `coverRestrict p b₀ (coverMap p' b₀ ≫
  incl) hf ⊗ id` sends `tensorSections (isPullback_cover p b₀) A' z` to
  `tensorSections (isPullback_cover p' b₀) A' (k.appTop z)`. The proof checks
  that the spectrum of `coverRestrict ⊗ id` followed by the identification
  `tensorIso` of `Spec (coverAlgebra p b₀ ⊗ A')` with the pullback equals
  `tensorIso` followed by `k`, on both projections, and then takes global
  sections, using `Scheme.ΓSpecIso_naturality`.

## The tautological frame of a base change (namespace `TorusEvaluation`)

- `coverTest ν V`: the pullback of `V` along `pν`, as a test over the curve.
- `coverProj ν V : coverTest ν V ⟶ V`, the first projection, and
  `coverSheet ν V`, the second projection, as a map to `Over.mk pν`.
- `coverFrame ν V`: the regular frame of the cameral cover over `coverTest ν V`
  given by the lift `coverSheet ν V` (`RegularTorusFrame.ofLift`; the whole of
  the split cameral cover lies over the regular open of `⊤`).
- `coverValue ev ν V x`: for a point `x : V ⟶ (centralizer X J₀ a).X`, the
  evaluation `ev.ev (coverFrame ν V) (coverProj ν V ≫ x)`, a character
  `Multiplicative M →* Γ(pullback V pν, ⊤)ˣ`.
- `sheet_coverProj ν V`: the sheet of the tautological lift followed by the
  pullback of `coverProj ν V` is the identity.

## Characters of the evaluation map

- `characterPoints_evaluationMap ev ν E U₀ b V x`: for a unit restriction `E`
  of `J` along `pν`, power coordinates `U₀ : PowerCoordinates J K I` and a basis
  `b` of the cocharacters `N`, the characters (`characterPoints`, module
  `FixedCharacters`) of the image of `x` under
  `E.evaluationMap ν U₀ ev (dualCharacter b R.toPerfPair)` are
  `coverValue ev ν V x`. The proof compares both on the dual basis characters
  (`character_ext`, `basisCharacters_dual`, `unitCoordinates_apply`) and uses
  `UnitRestriction.sheetValue_evaluationMap` in the tautological lift.

## Deck equivariance and the cover character

Here `σ` is an action of `W ⋊ Θ` on `Over.mk pν` compatible through `ν` with
the split cameral action (`hσ`), and `hev : ev.RespectsDeck δ F α hπ`.

- `contragredient_cameral_weight δ g m`: the contragredient of the cameral
  cocharacter representation along the pairing of the root datum sends `m` to
  `(weylLift δ g).weightEquiv m`.
- `coverValue_deck ev ν δ F α hπ σ hσ hev V x g m`: the value of
  `coverValue ev ν V x` at `(weylLift δ g).weightEquiv m` is the pullback, by
  the deck transformation of `σ g⁻¹` of the base changed test, of its value at
  `m`. The proof moves the frame by `g` (`RegularTorusFrame.ofLift_move`),
  identifies the moved frame with the restriction along the deck map
  (`RegularTorusFrame.ofLift_restrict`), and applies `hev` and the naturality
  of `ev`.
- `coverPoint ev ν δ F α hπ σ hσ b₀ hev A' x` (the entry definition): for
  `pν` affine, a point `b₀ : Spec R' ⟶` the curve, an `R'`-algebra `A'` and a
  point `x : algebraTest b₀ A' ⟶ (centralizer X J₀ a).X`, the point of
  `FixedWeil.points (coverAction pν b₀ σ) (contragredient R.toPerfPair
  (cameralRepresentation δ)) A'` whose character is `coverValue ev ν
  (algebraTest b₀ A') x` read in `coverAlgebra pν b₀ ⊗[R'] A'` through
  `tensorSections`. Its equivariance is `coverValue_deck` together with
  `tensorSections_deck`.
- `coverPoint_apply`: the value of `coverPoint` at `m` is
  `tensorSections (isPullback_cover pν b₀) A' (coverValue ev ν (algebraTest b₀ A') x m)`
  (by definition).

## Restriction along a map of covers

For `incl : Z' ⟶ Z`:

- `coverInclusion ν incl V : coverTest (incl ≫ ν) V ⟶ coverTest ν V`, the map
  of pullbacks induced by `incl`, with `coverInclusion_fst`,
  `coverInclusion_snd` and `coverInclusion_proj`
  (`coverInclusion ν incl V ≫ coverProj ν V = coverProj (incl ≫ ν) V`).
- `coverFrame_comp ν incl V`: `coverFrame (incl ≫ ν) V` is the restriction of
  `coverFrame ν V` along `coverInclusion ν incl V`.
- `coverValue_comp ev ν incl V x m`: `coverValue ev (incl ≫ ν) V x m` is the
  image of `coverValue ev ν V x m` under the pullback along
  `(coverInclusion ν incl V).left`, by `coverFrame_comp` and the naturality of
  `ev`.

## The marked component (namespace `SplitComponent`)

For a split component `A` of the cameral cover (module `SplitComponent`), the
marked component is `inclusion A.point`, with `A.toSplit = inclusion A.point ≫
A.ν` and projection `A.projection.left` to the curve, and
`discComponentMap A b₀ = coverMap A.projection.left b₀ ≫ inclusion A.point`
(module `CameralDiscFixed`).

- `coverPoint_restrict A b₀ E U b Q ev hev A' x x' hx m`: let `x'` be an
  `A'`-point of the base change along `b₀ : Spec k[[t]] ⟶` the curve of the
  fixed torus `Q.fixedGroup (A.fixedAction δ E U b)`, and suppose (`hx`) that
  its image in `K` under `Q.fixedInclusion` equals the image of `x` under
  `E.evaluationMap A.toSplit U ev (fun i => R.toPerfPair.symm (b.coord i))`,
  the map underlying `SplitComponent.fixedMap`. Then
  `coverRestrict _ b₀ (discComponentMap A b₀) (discComponentMap_comp A b₀) ⊗ id`
  sends the value of `TorusEvaluation.coverPoint ev A.ν δ F α hπ A.τ A.comm b₀
  hev A' x` at `m` to the value at `m` of the character
  `(coverFixedPointIso A.projection.left b₀ A.deck E U b R.toPerfPair
  ((cameralRepresentation δ).comp L.2.subtype) Q).hom.app A' x'` of `x'`.
  The proof applies `tensorSections_coverRestrict` with
  `k := (coverInclusion A.ν (inclusion A.point) (algebraTest b₀ A')).left`,
  then `coverValue_comp`, `characterPoints_evaluationMap` for `ν := A.toSplit`,
  and `hx`; the character of `x'` is by definition (`affineFixedPoints_apply`)
  `tensorSections` of the characters of its image in `K`.

Thus `coverPoint` is a whole-cover equivariant character extending the
character of `x'` on the marked component, the hypothesis `hχ` of
`SplitComponent.discFixedPointIso_hom_app` (module
`Langlands.Ngo.Hitchin.CameralDiscFixedApply`).
