# Trace with reverse coefficient maps along a torsor lying over another torsor

## Setting

`X` and `Z` are schemes and `Γ` a group. `Q : Action X.Etale Γ` is an étale `Γ`-scheme over
`X` and `P : Action Z.Etale Γ` an étale `Γ`-scheme over `Z`. As in
`Langlands.Geometry.EtaleTorsorSectionTrace`, `proj Q : Q.V.left ⟶ X` is the structure map and
`deck Q γ` the action of `γ` on the total scheme, so that `deck Q γ ≫ proj Q = proj Q`
(`deck_comp`). The data are

- a map of bases `f : Z ⟶ X` and a map of total schemes `w : P.V.left ⟶ Q.V.left` with
  `hw : w ≫ proj Q = proj P ≫ f`:

```
P.V.left --w--> Q.V.left
   | proj P        | proj Q
   Z ------f-----> X
```

- for the deck theorems, `hσ : ∀ γ, deck P γ ≫ w = w ≫ deck Q γ`: `w` is `Γ`-equivariant;
- a sheaf `𝓕` of `R`-modules on `X` and a sheaf `𝓖` of `R`-modules on `Q.V.left`, with
  coefficient maps `a : (proj Q)^* 𝓕 ⟶ 𝓖` and `δ : 𝓖 ⟶ (proj Q)^* 𝓕`.

The square is not assumed to be a pullback. Write `S` for the square comparison
`squareInverseImageIso R f w (proj Q) (proj P) hw 𝓕 : (proj P)^* f^* 𝓕 ≅ w^* (proj Q)^* 𝓕`
of `Langlands.Geometry.EtaleInverseImageTrivialFactors`. It is the triangle comparison
`(proj P)^* f^* 𝓕 ≅ (proj P ≫ f)^* 𝓕` followed by the inverse of the triangle comparison
`w^* (proj Q)^* 𝓕 ≅ (proj P ≫ f)^* 𝓕`; both are instances of `projectionInverseImageIso`.

## Coefficient maps

- `deckCoefficient Q R γ δ a : (deck Q γ)^* 𝓖 ⟶ 𝓖` is `(deck Q γ)^* δ`, followed by the deck
  identification `deckInverseImage Q R γ 𝓕 : (deck Q γ)^* (proj Q)^* 𝓕 ⟶ (proj Q)^* 𝓕` and
  by `a`. These are the coefficient maps of the summands in the Library theorem
  `stageTrace_pullback` (for `e = rfl`).
- `squareCoefficient Q P R hw a : (proj P)^* f^* 𝓕 ⟶ w^* 𝓖` is `S.hom` followed by `w^* a`.
- `squareReverse Q P R hw δ : w^* 𝓖 ⟶ (proj P)^* f^* 𝓕` is `w^* δ` followed by `S.inv`.

## Results

- `squareCoefficient_comp_squareReverse`: if `a ≫ δ = N • 𝟙` for a natural number `N`, then
  `squareCoefficient a ≫ squareReverse δ = N • 𝟙`. Proof: `w^*` maps `a ≫ δ` to `N • 𝟙`, and
  `S.hom ≫ S.inv = 𝟙`.
- `deckInverseImage_eq`: the deck identification `deckInverseImage P R γ F` of `P` at a sheaf
  `F` on `Z` is the component at `F` of the triangle comparison
  `projectionInverseImageIso R (proj P) (proj P) (deck P γ) (deck_comp P γ)`. Both are the
  composition comparison followed by the transport along `deck_comp P γ`, so this holds by
  definition.
- `squareInverseImageIso_deckInverseImage` (with `hσ`): for every `γ`,
  `(deck P γ)^* S.inv ≫ deckInverseImage P R γ (f^* 𝓕) ≫ S.hom` equals
  `squareInverseImageMap R w w (deck Q γ) (deck P γ) (hσ γ).symm ((proj Q)^* 𝓕)` followed by
  `w^* (deckInverseImage Q R γ 𝓕)`. Here `squareInverseImageMap` is the square comparison
  `(deck P γ)^* w^* ⟶ w^* (deck Q γ)^*` of the equivariance square. Proof: both sides are
  composed with the triangle comparison `w^* (proj Q)^* 𝓕 ≅ (proj P ≫ f)^* 𝓕`, which is an
  isomorphism. Every map in the resulting equation is a triangle comparison
  `projectionInverseImageIso` or a transport along an equality of maps
  (`inverseImageCongr`). The two sides are then matched by three instances of the pasting law
  `projectionInverseImageIso_paste`: for `f` along the deck transformation of `P`, for
  `proj Q` along `w` and `deck P γ`, and for `proj Q` along `deck Q γ` and `w`. Two further
  laws compare triangle comparisons along the equal maps `deck P γ ≫ w` and `w ≫ deck Q γ`:
  `projectionInverseImageIso_congr_comp` and `projectionInverseImageIso_congr_top`. The
  inverse of a transport is the transport along the reversed equality
  (`inverseImageCongr_inv_app`).
- `deck_squareReverse_squareCoefficient` (with `hσ`): for every `γ`,
  `(deck P γ)^* (squareReverse δ) ≫ deckInverseImage P R γ (f^* 𝓕) ≫ squareCoefficient a`
  equals `squareInverseImageMap R w w (deck Q γ) (deck P γ) (hσ γ).symm 𝓖` followed by
  `w^* (deckCoefficient Q R γ δ a)`. In words: the deck coefficient map of `P` for the
  induced coefficient maps is computed from the deck coefficient map of `Q`. Proof: the
  previous theorem, and the naturality of `squareInverseImageMap` in the coefficient sheaf
  (`squareInverseImageMap_naturality`), applied to `δ`.

## Traces

From here on `Γ` is finite, `hP : IsFiniteGeometricTorsor Z P`, and the sheaf categories on
`Z` and `P.V.left` and the category of `R`-modules have derived categories (the hypotheses of
`stageTrace`). `stageTrace P R hP n rfl F δ'` is the cohomology of a reverse coefficient map
`δ'` followed by the trace `H^n(P.V.left, (proj P)^* F) ⟶ H^n(Z, F)` of the torsor (module
`Langlands.Geometry.EtaleTorsorStageTrace`). `cohomologyPullbackWithCoefficients g R n α` is
cohomological pullback along `g` followed by the cohomology of a coefficient map `α`.

- `pullback_stageTrace_square`: if `a ≫ δ = N • 𝟙`, then pullback along `proj P` with
  coefficient map `squareCoefficient a`, followed by `stageTrace` of `P` at `f^* 𝓕` with
  reverse coefficient map `squareReverse δ`, is `(N * |Γ|) • 𝟙`. This is the Library theorem
  `pullback_stageTrace`, applied with `squareCoefficient_comp_squareReverse`.
- `stageTrace_pullback_square` (with `hσ`): `stageTrace` of `P` at `f^* 𝓕` with reverse
  coefficient map `squareReverse δ`, followed by pullback along `proj P` with coefficient map
  `squareCoefficient a`, is the sum over `γ ∈ Γ` of the pullbacks along `deck P γ` with
  coefficient maps `squareInverseImageMap R w w (deck Q γ) (deck P γ) (hσ γ).symm 𝓖 ≫
  w^* (deckCoefficient Q R γ δ a)`. Proof: the Library theorem `stageTrace_pullback` writes
  the composite as the sum over `γ` with coefficient maps
  `(deck P γ)^* (squareReverse δ) ≫ deckInverseImage P R γ (f^* 𝓕) ≫ squareCoefficient a`
  (the transports along `rfl` are identities, `inverseImageCongr_refl`). Then
  `deck_squareReverse_squareCoefficient` rewrites each summand.

## Use

The deck coefficient maps of a torsor `P` lying over `Q` are thus determined by those of `Q`.
This applies when `P` is the base change of a torsor `Q` along `f`, for instance the
restriction of a torsor to a fibre of a model, without identifying the deck transformations
of `P` with those of a chosen fibre product: only the equivariance `hσ` of `w` is used.
