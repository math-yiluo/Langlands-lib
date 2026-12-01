import Mathlib.Tactic.LinearCombination
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierProjectorFacts
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierProjectorDescent
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierChartAction
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierScalars
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierProductChart
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.UnitCoherence
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.StalkLowerStarProj

/-!
# Stalks of the condensed Artin–Schreier sheaf at points with a chosen root

Let `q : 𝔸¹ ⟶ 𝔸¹` be the Artin–Schreier map `u ↦ u^{|k|} - u` over a finite field `k`, and
let `L_ψ = condensedArtinSchreierSheaf Λ k ψ` be the image of the character projector
`e_ψ = |k|⁻¹ ∑ₐ ψ(-a) τₐ` on `q_* Λ`. For a point `y : P ⟶ 𝔸¹` with a chosen root
`w : P ⟶ 𝔸¹`, `w ≫ q = y`, the inclusion `L_ψ ⟶ q_* Λ` followed by evaluation on the sheet
through `w` gives a morphism `y^* L_ψ ⟶ Λ_P` (`condensedArtinSchreierStalkChart`). When `|k|` is
invertible in `Γ(Λ)` it is an isomorphism (`isIso_condensedArtinSchreierStalkChart`); without
this hypothesis it need not be (if `Γ(Λ)` has characteristic `char k`, the inverse of `|k|` in
`e_ψ` is the total-function value `0`, so `e_ψ = 0` and `L_ψ = 0`). Under the same hypothesis,
replacing the root `w` by its translate `w + c` multiplies this chart by `ψ(c)`
(`condensedArtinSchreierStalkChart_translation`), and the chart is compatible with
pullback along `σ : P' ⟶ P` (`condensedArtinSchreierStalkChart_comp_left`).
-/

noncomputable section

set_option quotPrecheck false

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.ProEtale
open scoped CategoryTheory.Obj

-- Instance search must find the same `EssentiallySmall` proof as the imported constructions
-- (the monoidal structure on condensed abelian groups depends on it); otherwise the ring
-- objects `Λ_X` are not recognised as commutative and unification times out.
attribute [-instance] InternalAbelianSheafModule.comparison_essentiallySmall

namespace Langlands.Henniart.Laumon

section CharacterAverage

variable {C : Type*} [Category C] [Preadditive C] {K : Type*} [CommRing K] [Linear K C]
  {G : Type*} [AddCommGroup G] [Fintype G] [Invertible (Fintype.card G : K)]

/-- The character average `∑ₐ |G|⁻¹ χ(-a) τₐ` of an action `τ` of a finite abelian group
is a `χ`-eigenvector for composition with each `τ_b`. -/
theorem characterAverage_comp {P : C} (τ : G → (P ⟶ P))
    (hτ : ∀ a b, τ a ≫ τ b = τ (a + b)) (χ : AddChar G K) (b : G) :
    (∑ a : G, (⅟(Fintype.card G : K) * χ (-a)) • τ a) ≫ τ b =
      χ b • ∑ a : G, (⅟(Fintype.card G : K) * χ (-a)) • τ a := by
  classical
  simp only [Preadditive.sum_comp, Linear.smul_comp, hτ, Finset.smul_sum, smul_smul]
  refine Fintype.sum_equiv (Equiv.addRight b) _ _ fun a ↦ ?_
  simp only [Equiv.coe_addRight, neg_add_rev]
  congr 1
  have h : χ b * χ (-b) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  rw [AddChar.map_add_eq_mul]
  linear_combination (-(⅟(Fintype.card G : K) * χ (-a))) * h

end CharacterAverage


section Sheet

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The comparison `σ^* Λ_P ≅ Λ_{P'}` of the regular modules under the pullback along
`σ : P' ⟶ P`: `Mod.regularMapIso` for the strong monoidal functor `σ^*`, with the
commutativity of the coefficient rings given by `isCommMonObj_condensedRingObj` and the
monoidal structure by `CondensedRing.monoidal_upperStar`. -/
abbrev condensedRegularPullbackIso {P P' : Scheme.{u}} (σ : P' ⟶ P) :
    (CondensedRing.upperStar Λ σ).obj (Mod.regular (condensedRingObj Λ P)) ≅
      Mod.regular (condensedRingObj Λ P') :=
  @Mod.regularMapIso _ _ _ _ _ _ _ _ _ _ _ _ _ _ (condensedRingObj Λ P) _
    (isCommMonObj_condensedRingObj Λ P) _ _ (isCommMonObj_condensedRingObj Λ P')
    (CondensedRing.upperStar Λ σ) (CondensedRing.monoidal_upperStar Λ σ)

/-- The comparisons of the regular modules are compatible with the composition isomorphism
`(σ ≫ t)^* ≅ t^* ⋙ σ^*`. -/
theorem condensedRegularPullbackIso_comp {X P P' : Scheme.{u}} (σ : P' ⟶ P) (t : P ⟶ X) :
    (CondensedRing.upperStarComp Λ σ t).inv.app (Mod.regular (condensedRingObj Λ X)) ≫
        (condensedRegularPullbackIso Λ (σ ≫ t)).hom =
      (CondensedRing.upperStar Λ σ).map (condensedRegularPullbackIso Λ t).hom ≫
        (condensedRegularPullbackIso Λ σ).hom := by
  rw [← cancel_epi ((CondensedRing.upperStarComp Λ σ t).hom.app
    (Mod.regular (condensedRingObj Λ X))), Iso.hom_inv_id_app_assoc]
  exact (CondensedRing.upperStarComp_hom_app_unit Λ σ t).symm

/-- Sheet evaluation depends only on the sheet, not on the proof that it lies over `y`. -/
theorem condensedRegularSheetProjection_congr {X Y P : Scheme.{u}} (f : X ⟶ Y) (y : P ⟶ Y)
    {t t' : P ⟶ X} (h : t = t') (ht : t ≫ f = y) (ht' : t' ≫ f = y) :
    condensedRegularSheetProjection Λ f y t ht =
      condensedRegularSheetProjection Λ f y t' ht' := by
  subst h
  rfl

/-- Sheet evaluation is compatible with pullback along `σ : P' ⟶ P`: evaluating on the
sheet `σ ≫ t` over `σ ≫ y` is the pullback by `σ` of evaluating on the sheet `t` over `y`. -/
theorem condensedRegularSheetProjection_comp_left {X Y P P' : Scheme.{u}} (f : X ⟶ Y)
    (σ : P' ⟶ P) (y : P ⟶ Y) (t : P ⟶ X) (ht : t ≫ f = y) :
    condensedRegularSheetProjection Λ f (σ ≫ y) (σ ≫ t) (by rw [Category.assoc, ht]) =
      (CondensedRing.upperStarComp Λ σ y).hom.app
          ((CondensedRing.lowerStar Λ f).obj (Mod.regular (condensedRingObj Λ X))) ≫
        (CondensedRing.upperStar Λ σ).map (condensedRegularSheetProjection Λ f y t ht) ≫
        (condensedRegularPullbackIso Λ σ).hom := by
  unfold condensedRegularSheetProjection
  rw [CondensedRing.stalkLowerStarProj_comp_left Λ σ ht, Functor.map_comp]
  simp only [Category.assoc]
  rw [condensedRegularPullbackIso_comp]

end Sheet

section ArtinSchreier

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  (k : Type u) [Field k] [Fintype k]

set_option hygiene false in
local notation "𝔸" => AffineSpace PUnit.{u + 1} (Spec (CommRingCat.of k))
set_option hygiene false in
local notation "q" =>
  AffineSpace.artinSchreierMap PUnit.{u + 1} (Spec (CommRingCat.of k)) (Fintype.card k)

/-- The translation actions on `q_* Λ` compose additively: `τ_a ≫ τ_b = τ_{a+b}`. -/
theorem condensedArtinSchreierTranslationAction_comp (a b : k) :
    (condensedArtinSchreierTranslationAction Λ k a).asHom ≫
        (condensedArtinSchreierTranslationAction Λ k b).asHom =
      (condensedArtinSchreierTranslationAction Λ k (a + b)).asHom := by
  let := condensedArtinSchreierPullback_reflectsIsomorphisms Λ k
  let := Functor.faithful_of_preservesEqualizers_of_reflectsIsomorphisms
    (CondensedRing.upperStar Λ q)
  have := condensedArtinSchreierChart_isIso Λ k
  apply (CondensedRing.upperStar Λ q).map_injective
  apply (cancel_mono (Pi.lift (fun j : Fin (Fintype.card k) ↦
    condensedArtinSchreierChartProjection Λ k ((Fintype.equivFin k).symm j)))).1
  apply Pi.hom_ext
  intro c
  simp only [Category.assoc, Pi.lift_comp_π]
  rw [Functor.map_comp, Category.assoc,
    condensedArtinSchreierChart_translation, condensedArtinSchreierChart_translation,
    condensedArtinSchreierChart_translation, add_assoc, add_comm b a]

/-- Evaluation of sections of `q_* Λ` at a point `y : P ⟶ 𝔸¹` on the sheet through a root
`w`, `w ≫ q = y`, normalized to the regular module: `condensedRegularSheetProjection` for the
Artin–Schreier cover, with source written as `y^* (q_* Λ)`. -/
def condensedArtinSchreierSheetProjection {P : Scheme.{u}} (y w : P ⟶ 𝔸) (hw : w ≫ q = y) :
    (CondensedRing.upperStar Λ y).obj (condensedArtinSchreierPushforward Λ k) ⟶
      Mod.regular (condensedRingObj Λ P) :=
  condensedRegularSheetProjection Λ q y w hw

/-- Sheet evaluation depends only on the root, not on the proof that it is a root. -/
theorem condensedArtinSchreierSheetProjection_congr {P : Scheme.{u}} (y : P ⟶ 𝔸)
    {w w' : P ⟶ 𝔸} (h : w = w') (hw : w ≫ q = y) (hw' : w' ≫ q = y) :
    condensedArtinSchreierSheetProjection Λ k y w hw =
      condensedArtinSchreierSheetProjection Λ k y w' hw' := by
  subst h
  rfl

/-- At the tautological point `q`, evaluation on the sheet `τ_a` is the chart projection on
the sheet labelled `a`. -/
theorem condensedArtinSchreierSheetProjection_translation_eq (a : k) :
    condensedArtinSchreierSheetProjection Λ k q (Etale.artinSchreierTranslation k a)
        (Etale.artinSchreierTranslation_comp_artinSchreierMap k a) =
      condensedArtinSchreierChartProjection Λ k a :=
  rfl

/-- Sheet evaluation is compatible with pullback along `σ : P' ⟶ P`: evaluating at
`σ ≫ y` on the sheet `σ ≫ w` is the pullback by `σ` of evaluating at `y` on the sheet `w`. -/
theorem condensedArtinSchreierSheetProjection_comp_left {P P' : Scheme.{u}} (σ : P' ⟶ P)
    (y w : P ⟶ 𝔸) (hw : w ≫ q = y) :
    condensedArtinSchreierSheetProjection Λ k (σ ≫ y) (σ ≫ w) (by rw [Category.assoc, hw]) =
      (CondensedRing.upperStarComp Λ σ y).hom.app (condensedArtinSchreierPushforward Λ k) ≫
        (CondensedRing.upperStar Λ σ).map (condensedArtinSchreierSheetProjection Λ k y w hw) ≫
        (condensedRegularPullbackIso Λ σ).hom :=
  condensedRegularSheetProjection_comp_left Λ q σ y w hw

/-- Translating sections by `τ_c` and then evaluating at `w ≫ q` on the sheet `w ≫ τ_a`
is evaluation on the sheet `w ≫ τ_{a+c}`. -/
theorem condensedArtinSchreierSheetProjection_translation {P : Scheme.{u}} (w : P ⟶ 𝔸)
    (a c : k) :
    (CondensedRing.upperStar Λ (w ≫ q)).map
          (condensedArtinSchreierTranslationAction Λ k c).asHom ≫
        condensedArtinSchreierSheetProjection Λ k (w ≫ q)
          (w ≫ Etale.artinSchreierTranslation k a)
          (by rw [Category.assoc, Etale.artinSchreierTranslation_comp_artinSchreierMap]) =
      condensedArtinSchreierSheetProjection Λ k (w ≫ q)
        (w ≫ Etale.artinSchreierTranslation k (a + c))
        (by rw [Category.assoc, Etale.artinSchreierTranslation_comp_artinSchreierMap]) := by
  have h (b : k) := condensedArtinSchreierSheetProjection_comp_left Λ k w q
    (Etale.artinSchreierTranslation k b)
    (Etale.artinSchreierTranslation_comp_artinSchreierMap k b)
  simp only [condensedArtinSchreierSheetProjection_translation_eq] at h
  rw [h, h, NatTrans.naturality_assoc, Functor.comp_map, ← Functor.map_comp_assoc,
    condensedArtinSchreierChart_translation]

variable [Invertible (Fintype.card k : MonObj.Γ Λ)]

/-- The character projector is a `ψ`-eigenvector for the translations:
`e_ψ ≫ τ_c = ψ(c) • e_ψ`. -/
theorem condensedArtinSchreierProjector_comp_translationAction (ψ : AddChar k (MonObj.Γ Λ))
    (c : k) :
    let := Mod.linearOfRingHom (MonObj.Γ.mapFunctor (upperStarFromPoint 𝔸) (R := Λ))
    (condensedArtinSchreierProjector Λ k ψ).asHom ≫
        (condensedArtinSchreierTranslationAction Λ k c).asHom =
      ψ c • (condensedArtinSchreierProjector Λ k ψ).asHom := by
  let := Mod.linearOfRingHom (MonObj.Γ.mapFunctor (upperStarFromPoint 𝔸) (R := Λ))
  have he := congrArg End.asHom (condensedArtinSchreierProjector_eq_sum Λ k ψ)
  simp only [End.sum_asHom, End.smul_asHom] at he
  rw [he]
  exact characterAverage_comp (fun a ↦ (condensedArtinSchreierTranslationAction Λ k a).asHom)
    (condensedArtinSchreierTranslationAction_comp Λ k) ψ c

/-- The inclusion of the character image `L_ψ` into `q_* Λ`. -/
def condensedArtinSchreierSheafι (ψ : AddChar k (MonObj.Γ Λ)) :
    condensedArtinSchreierSheaf Λ k ψ ⟶ condensedArtinSchreierPushforward Λ k :=
  image.ι (condensedArtinSchreierProjector Λ k ψ).asHom

/-- Sections of `L_ψ` are `ψ`-eigenvectors for the translations:
`ι ≫ τ_c = ψ(c) • ι`. -/
theorem condensedArtinSchreierSheafι_comp_translationAction (ψ : AddChar k (MonObj.Γ Λ))
    (c : k) :
    let := Mod.linearOfRingHom (MonObj.Γ.mapFunctor (upperStarFromPoint 𝔸) (R := Λ))
    condensedArtinSchreierSheafι Λ k ψ ≫ (condensedArtinSchreierTranslationAction Λ k c).asHom =
      ψ c • condensedArtinSchreierSheafι Λ k ψ := by
  let := Mod.linearOfRingHom (MonObj.Γ.mapFunctor (upperStarFromPoint 𝔸) (R := Λ))
  have h : image.ι (condensedArtinSchreierProjector Λ k ψ).asHom ≫
        (condensedArtinSchreierTranslationAction Λ k c).asHom =
      ψ c • image.ι (condensedArtinSchreierProjector Λ k ψ).asHom := by
    rw [← cancel_epi (factorThruImage (condensedArtinSchreierProjector Λ k ψ).asHom),
      image.fac_assoc, Linear.comp_smul, image.fac]
    exact condensedArtinSchreierProjector_comp_translationAction Λ k ψ c
  exact h

/-- The chart `y^* L_ψ ⟶ Λ_P` of the stalk of the condensed Artin–Schreier sheaf
`L_ψ = condensedArtinSchreierSheaf Λ k ψ` at a point `y : P ⟶ 𝔸¹` with a chosen root
`w : P ⟶ 𝔸¹`, `w ≫ q = y`: the inclusion of the character image into `q_* Λ` followed by
evaluation on the sheet through `w`. -/
def condensedArtinSchreierStalkChart (ψ : AddChar k (MonObj.Γ Λ)) {P : Scheme.{u}}
    (y w : P ⟶ 𝔸) (hw : w ≫ q = y) :
    (CondensedRing.upperStar Λ y).obj (condensedArtinSchreierSheaf Λ k ψ) ⟶
      Mod.regular (condensedRingObj Λ P) :=
  (CondensedRing.upperStar Λ y).map (condensedArtinSchreierSheafι Λ k ψ) ≫
    condensedArtinSchreierSheetProjection Λ k y w hw

omit [Invertible (Fintype.card k : MonObj.Γ Λ)] in
/-- The stalk chart depends only on the root, not on the proof that it is a root. -/
theorem condensedArtinSchreierStalkChart_congr (ψ : AddChar k (MonObj.Γ Λ)) {P : Scheme.{u}}
    (y : P ⟶ 𝔸) {w w' : P ⟶ 𝔸} (h : w = w') (hw : w ≫ q = y) (hw' : w' ≫ q = y) :
    condensedArtinSchreierStalkChart Λ k ψ y w hw =
      condensedArtinSchreierStalkChart Λ k ψ y w' hw' := by
  subst h
  rfl

omit [Invertible (Fintype.card k : MonObj.Γ Λ)] in
/-- The stalk chart is compatible with pullback along `σ : P' ⟶ P`. -/
theorem condensedArtinSchreierStalkChart_comp_left (ψ : AddChar k (MonObj.Γ Λ))
    {P P' : Scheme.{u}} (σ : P' ⟶ P) (y w : P ⟶ 𝔸) (hw : w ≫ q = y) :
    condensedArtinSchreierStalkChart Λ k ψ (σ ≫ y) (σ ≫ w) (by rw [Category.assoc, hw]) =
      (CondensedRing.upperStarComp Λ σ y).hom.app (condensedArtinSchreierSheaf Λ k ψ) ≫
        (CondensedRing.upperStar Λ σ).map (condensedArtinSchreierStalkChart Λ k ψ y w hw) ≫
        (condensedRegularPullbackIso Λ σ).hom := by
  have h := (CondensedRing.upperStarComp Λ σ y).hom.naturality
    (condensedArtinSchreierSheafι Λ k ψ)
  simp only [Functor.comp_map] at h
  unfold condensedArtinSchreierStalkChart
  rw [condensedArtinSchreierSheetProjection_comp_left Λ k σ y w hw, reassoc_of% h,
    Functor.map_comp, Category.assoc]

omit [Invertible (Fintype.card k : MonObj.Γ Λ)] in
/-- At the tautological point `q` with root `𝟙`, the stalk chart is the inclusion of the
character image followed by the counit of `q^* ⊣ q_*`. -/
theorem condensedArtinSchreierStalkChart_id (ψ : AddChar k (MonObj.Γ Λ)) :
    condensedArtinSchreierStalkChart Λ k ψ q (𝟙 𝔸) (Category.id_comp _) =
      (CondensedRing.upperStar Λ q).map (condensedArtinSchreierSheafι Λ k ψ) ≫
        (CondensedRing.upperStarLowerStarAdjunction Λ q).counit.app
          (Mod.regular (condensedRingObj Λ 𝔸)) := by
  unfold condensedArtinSchreierStalkChart
  rw [condensedArtinSchreierSheetProjection_congr Λ k q
    (Etale.artinSchreierTranslation_zero k).symm _
    (Etale.artinSchreierTranslation_comp_artinSchreierMap k 0),
    condensedArtinSchreierSheetProjection_translation_eq, condensedArtinSchreierChart_zero]

instance isIso_condensedArtinSchreierStalkChart (ψ : AddChar k (MonObj.Γ Λ)) {P : Scheme.{u}}
    (y w : P ⟶ 𝔸) (hw : w ≫ q = y) :
    IsIso (condensedArtinSchreierStalkChart Λ k ψ y w hw) := by
  subst hw
  have h0 : IsIso (condensedArtinSchreierStalkChart Λ k ψ q (𝟙 𝔸) (Category.id_comp _)) := by
    rw [condensedArtinSchreierStalkChart_id]
    exact condensedArtinSchreierProjector_evaluation Λ k ψ
  rw [condensedArtinSchreierStalkChart_congr Λ k ψ (w ≫ q) (Category.comp_id w).symm _
      (by rw [Category.assoc, Category.id_comp]),
    condensedArtinSchreierStalkChart_comp_left Λ k ψ w q (𝟙 𝔸) (Category.id_comp _)]
  infer_instance

/-- Replacing the root `w` by its translate `w ≫ τ_c` multiplies the stalk chart by `ψ(c)`. -/
theorem condensedArtinSchreierStalkChart_translation (ψ : AddChar k (MonObj.Γ Λ))
    {P : Scheme.{u}} (y w : P ⟶ 𝔸) (hw : w ≫ q = y) (c : k) :
    let := Mod.linearOfRingHom (MonObj.Γ.mapFunctor (upperStarFromPoint P) (R := Λ))
    condensedArtinSchreierStalkChart Λ k ψ y (w ≫ Etale.artinSchreierTranslation k c)
        (by rw [Category.assoc, Etale.artinSchreierTranslation_comp_artinSchreierMap, hw]) =
      ψ c • condensedArtinSchreierStalkChart Λ k ψ y w hw := by
  subst hw
  let := Mod.linearOfRingHom (MonObj.Γ.mapFunctor (upperStarFromPoint P) (R := Λ))
  let := Mod.linearOfRingHom (MonObj.Γ.mapFunctor (upperStarFromPoint 𝔸) (R := Λ))
  have := condensedModulePullback_linear Λ (w ≫ q)
  have h1 : (CondensedRing.upperStar Λ (w ≫ q)).map
        (condensedArtinSchreierTranslationAction Λ k c).asHom ≫
        condensedArtinSchreierSheetProjection Λ k (w ≫ q) w rfl =
      condensedArtinSchreierSheetProjection Λ k (w ≫ q) (w ≫ Etale.artinSchreierTranslation k c)
        (by rw [Category.assoc, Etale.artinSchreierTranslation_comp_artinSchreierMap]) := by
    have h := condensedArtinSchreierSheetProjection_translation Λ k w 0 c
    rwa [condensedArtinSchreierSheetProjection_congr Λ k (w ≫ q)
        (w := w ≫ Etale.artinSchreierTranslation k 0) (w' := w)
        (by rw [Etale.artinSchreierTranslation_zero, Category.comp_id]) _ rfl,
      condensedArtinSchreierSheetProjection_congr Λ k (w ≫ q)
        (w := w ≫ Etale.artinSchreierTranslation k (0 + c))
        (w' := w ≫ Etale.artinSchreierTranslation k c) (by rw [zero_add]) _
        (by rw [Category.assoc, Etale.artinSchreierTranslation_comp_artinSchreierMap])] at h
  unfold condensedArtinSchreierStalkChart
  rw [← h1, ← Category.assoc, ← Functor.map_comp,
    condensedArtinSchreierSheafι_comp_translationAction, Functor.map_smul, Linear.smul_comp]

end ArtinSchreier

end Langlands.Henniart.Laumon
