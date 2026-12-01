# Stalks of the condensed Artin–Schreier sheaf at points with a chosen root

Let `k` be a finite field with `q = Fintype.card k` elements, `Λ` a commutative ring object in
condensed abelian groups, `𝔸 = 𝔸¹_k` the affine line and `q : 𝔸 ⟶ 𝔸` the Artin–Schreier map
`u ↦ u^q − u` (`AffineSpace.artinSchreierMap`). The weil-conjectures library defines the
pushforward `q_* Λ` (`condensedArtinSchreierPushforward`), the action of `k` on it by the deck
translations `τ_a : u ↦ u + a` (`condensedArtinSchreierTranslationAction`), the character
projector `e_ψ = q⁻¹ ∑ₐ ψ(−a) τ_a` of an additive character `ψ : k → Γ(Λ)`
(`condensedArtinSchreierProjector`, `condensedArtinSchreierProjector_eq_sum`) and the
Artin–Schreier sheaf `L_ψ` as the image of `e_ψ` (`condensedArtinSchreierSheaf`). This module
describes the stalks of `L_ψ` at points `y : P ⟶ 𝔸` that come with a root `w : P ⟶ 𝔸`,
`w ≫ q = y`, and how they change when the root is translated. The sheaf `L_ψ` is the
condensed form of the ℓ-adic sheaf of Laumon (1987), (1.1.3), pp. 138–139, defined from the
Lang isogeny of `𝔾_a` and the character `ψ`. The translation formula below is what makes a
Galois automorphism that moves a root of `u^q − u = y` by `c` act on the stalk by a scalar
determined by `ψ(c)`. All declarations are
in the namespace `Langlands.Henniart.Laumon`.

## A character average

`characterAverage_comp`: in a `K`-linear preadditive category, if `τ : G → End P` is an action
of a finite abelian group (`τ a ≫ τ b = τ (a + b)`) whose order is invertible in `K`, and `χ`
is an additive character of `G` with values in `K`, then the average
`e = ∑ₐ |G|⁻¹ χ(−a) τ_a` satisfies `e ≫ τ_b = χ(b) • e`. The proof reindexes the sum by
`a ↦ a + b` and uses `χ(b) χ(−b) = 1`.

## Evaluation on a sheet

For a morphism `f : X ⟶ Y`, a point `y : P ⟶ Y` and a lift `t : P ⟶ X` of `y`, the
weil-conjectures library defines the evaluation `y^* f_* Λ_X ⟶ Λ_P` on the sheet through `t`
(`condensedRegularSheetProjection`).

- `condensedRegularPullbackIso Λ σ : σ^* Λ_P ≅ Λ_{P'}` is the comparison of the regular modules
  under the strong monoidal pullback `σ^*` along `σ : P' ⟶ P` (Mathlib's `Mod.regularMapIso`,
  with the commutative ring structure `isCommMonObj_condensedRingObj` and the monoidal structure
  `CondensedRing.monoidal_upperStar` given explicitly).
  `condensedRegularPullbackIso_comp` states its compatibility with the composition isomorphism
  `(σ ≫ t)^* ≅ t^* ⋙ σ^*`; it is `CondensedRing.upperStarComp_hom_app_unit`.
- `condensedRegularSheetProjection_congr`: the evaluation depends only on the sheet.
- `condensedRegularSheetProjection_comp_left`: evaluating at `σ ≫ y` on the sheet `σ ≫ t` is
  the pullback by `σ` of evaluating at `y` on the sheet `t`, composed with the comparison
  isomorphisms. The proof combines `CondensedRing.stalkLowerStarProj_comp_left` with
  `condensedRegularPullbackIso_comp`.

## The Artin–Schreier sheaf

- `condensedArtinSchreierTranslationAction_comp`: `τ_a ≫ τ_b = τ_{a+b}`. Both sides are compared
  after the faithful pullback `q^*` (`condensedArtinSchreierPullback_reflectsIsomorphisms`) and
  the chart of `q^* q_* Λ` as a product of copies of `Λ` indexed by `k`
  (`condensedArtinSchreierChart_isIso`, `condensedArtinSchreierChart_translation`).
- `condensedArtinSchreierSheetProjection Λ k y w hw : y^*(q_* Λ) ⟶ Λ_P` is
  `condensedRegularSheetProjection` for `q`, with its source written as `y^*(q_* Λ)`.
  `_congr` (independence of the proof of `w ≫ q = y`), `_translation_eq` (at the tautological
  point `q` and the root `τ_a` it is the chart projection labelled `a`), `_comp_left`
  (compatibility with pullback along `σ : P' ⟶ P`) and `_translation` (translating by `τ_c`
  and then evaluating on the sheet `w ≫ τ_a` is evaluating on the sheet `w ≫ τ_{a+c}`) are its
  properties. The last one is reduced by `_comp_left` to the tautological point, where it is
  `condensedArtinSchreierChart_translation`.
- `condensedArtinSchreierProjector_comp_translationAction`: `e_ψ ≫ τ_c = ψ(c) • e_ψ`, from
  `characterAverage_comp` applied to the expansion `condensedArtinSchreierProjector_eq_sum`.
  Here and below the scalars of `Γ(Λ)` act on module objects over `Λ_X` through
  `Mod.linearOfRingHom` for the ring map `Γ(Λ) ⟶ Γ(Λ_X)` of `upperStarFromPoint X`.
- `condensedArtinSchreierSheafι Λ k ψ : L_ψ ⟶ q_* Λ` is the inclusion of the image, and
  `condensedArtinSchreierSheafι_comp_translationAction` states `ι ≫ τ_c = ψ(c) • ι`: cancel the
  epimorphism `factorThruImage e_ψ` and use the previous item.

## The stalk chart

`condensedArtinSchreierStalkChart Λ k ψ y w hw : y^* L_ψ ⟶ Λ_P` is `y^*(ι)` followed by the
evaluation on the sheet through the root `w`.

- `condensedArtinSchreierStalkChart_congr`: it depends only on the root.
- `condensedArtinSchreierStalkChart_comp_left`: for `σ : P' ⟶ P`, the chart at `σ ≫ y` with
  root `σ ≫ w` is `(σ ≫ y)^* L_ψ ≅ σ^* y^* L_ψ`, followed by `σ^*` of the chart at `y` and the
  comparison `σ^* Λ_P ≅ Λ_{P'}`.
- `condensedArtinSchreierStalkChart_id`: at the tautological point `q` with root `𝟙`, it is
  `q^*(ι)` followed by the counit of `q^* ⊣ q_*`.
- `isIso_condensedArtinSchreierStalkChart`: the chart is an isomorphism, assuming `q` is
  invertible in `Γ(Λ)`. At the tautological point this is
  `condensedArtinSchreierProjector_evaluation`; a general point `y = w ≫ q` is the pullback of
  the tautological point along `w`, and `_comp_left` transports the statement.
- `condensedArtinSchreierStalkChart_translation`: replacing the root `w` by `w ≫ τ_c`
  multiplies the chart by `ψ(c)`. The chart at `w ≫ τ_c` is `y^*(ι ≫ τ_c)` followed by
  evaluation on the sheet through `w` (`condensedArtinSchreierSheetProjection_translation` with
  `a = 0`), and `ι ≫ τ_c = ψ(c) • ι`.

## Sources

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture
  de Weil*, Publ. Math. IHÉS 65 (1987), `laumon-1987-fourier-weil`, (1.1.3), pp. 138–139: the
  sheaf `L_ψ` defined from the Lang isogeny of `𝔾_a` and the character `ψ`.
- The constructions `condensedArtinSchreierPushforward`, `condensedArtinSchreierSheaf`,
  `condensedRegularSheetProjection` and the chart lemmas are from the weil-conjectures library
  (`WeilConjectures.AlgebraicGeometry.CondensedArtinSchreier*`).
