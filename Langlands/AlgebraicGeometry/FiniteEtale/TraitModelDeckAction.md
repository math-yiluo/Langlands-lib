# Deck actions on finite étale models over a discrete valuation ring

## Setting

Throughout, `O` is a domain with fraction field `K` (`IsFractionRing O K`), and
`f : 𝒳 ⟶ Spec O` is a smooth morphism. Its generic fibre is given by a pullback
square `h : IsPullback j p f (Spec.map (algebraMap O K))` with `j : X ⟶ 𝒳` and
`p : X ⟶ Spec K`. The torsor theorem at the end also assumes that `O` is a discrete
valuation ring; the other results use only that `O` is a domain.

`G` is a group and `P : Action X.Etale G` an étale scheme `P.V` over `X` with an
action of `G` by automorphisms over `X`. `𝒴 : Cover 𝒳` is a finite étale cover of
the model. The hypothesis `hY : IsPullback jY P.V.hom 𝒴.obj.hom j`, with
`jY : P.V.left ⟶ 𝒴.obj.left`, says that the restriction of `𝒴` to the generic fibre
is `P.V`. Finally `φ : G → (𝒴.obj.left ⟶ 𝒴.obj.left)` is a family of endomorphisms
of `𝒴` with two hypotheses:

- `hφ : ∀ g, φ g ≫ 𝒴.obj.hom = 𝒴.obj.hom`: each `φ g` is a morphism over `𝒳`;
- `hjφ : ∀ g, jY ≫ φ g = (P.ρ g).asHom.left ≫ jY`: on the generic fibre, `φ g`
  restricts to the deck transformation of `g` on `P`.

## Uniqueness of model endomorphisms

`modelCover_hom_ext` takes two endomorphisms `a b` of `𝒴.obj.left` over `𝒳` with
`jY ≫ a = jY ≫ b` and concludes `a = b`. There are three steps.

- The source is reduced: `𝒴.obj.left` is smooth over `Spec O`, as the composite of
  the étale map `𝒴.obj.hom` with `f`, and `O` is reduced
  (`SmoothReducedBase.isReduced_of_smooth_over_spec`).
- `jY` is dominant: pasting `hY` onto `h` shows that `P.V.left` is the generic fibre
  of the smooth model `𝒴.obj.left ⟶ Spec O`, and the generic fibre of such a model
  is dense (`TraitModel.dense_range_of_isPullback`).
- The target is separated over `𝒳`, since `𝒴.obj.hom` is finite. Mathlib's
  `ext_of_isDominant_of_isSeparated` then gives `a = b`.

## The action on the model

`modelDeck_mul` and `modelDeck_one` (under `hY`, `hφ` and `hjφ`) state
`φ (g * g') = φ g' ≫ φ g` and `φ 1 = 𝟙 _`. Both sides are endomorphisms of `𝒴`
over `𝒳`. Their restrictions to the generic fibre agree: rewriting with `hjφ`
reduces this to the corresponding identity for the action `P`. So
`modelCover_hom_ext` applies.

`modelDeckAction P 𝒴 φ h hY hφ hjφ : Action (Cover 𝒳) G` is the action of `G` on
the cover `𝒴` whose element `g` acts by the morphism over `𝒳` with underlying map
`φ g`. Its group laws are `modelDeck_one` and `modelDeck_mul`. The simp lemmas
`modelDeckAction_V` and `modelDeckAction_ρ_left` record that its object is `𝒴` and
that `g` acts by `φ g`; both hold by definition.

## The torsor property

`modelDeckAction_isFiniteGeometricTorsor` assumes in addition that `O` is a discrete
valuation ring and that `P` is a finite geometric `G`-torsor over `X`
(`hP : IsFiniteGeometricTorsor X P`). It concludes that the model action, viewed as
an étale `G`-cover through `(coverToEtale 𝒳).mapAction G`, is a finite geometric
`G`-torsor over `𝒳`.

The proof applies `isFiniteGeometricTorsor_of_smooth_generic`, which needs `G`
finite (part of `hP`) and two conditions over the range of `j`.

- Surjectivity over the generic fibre: a point `j x` is the image of `jY w`, where
  `w` is a point of `P.V` over `x` (from the surjectivity in `hP`). This uses the
  commutativity of `hY`.
- Simple transitivity on geometric fibres over the generic fibre. The maps `j` and
  `jY` are open immersions: `j` by `isOpenImmersion_of_isPullback_trait`, and `jY`
  as the base change of `j` along `𝒴.obj.hom`. Let `a b : Spec Ω ⟶ 𝒴.obj.left` be
  geometric points with a common image in `𝒳` lying in the range of `j`. That
  common image factors through `j` by a map `t`. By `hY`, `a` and `b` lift to
  geometric points `a'` and `b'` of `P.V` over `t`. Since `jY` is a monomorphism,
  `hjφ` gives `a ≫ φ g = b` if and only if `a' ≫ (P.ρ g).asHom.left = b'`. The
  unique group element given by `hP` for `a'`, `b'` is therefore the unique one for
  `a`, `b`.

## Use

A finite étale model of a generic-fibre torsor, together with lifts of its deck
transformations, carries the structure of a torsor on the whole model. This is
how deck transformations of a level covering of a Shimura variety transport to
the special fibre of a smooth model.
