import Langlands.MathlibBase
import WeilConjectures.AlgebraicGeometry.ArtinSchreierTrace.ArtinSchreierCoefficientPull
import WeilConjectures.AlgebraicGeometry.ArtinSchreierTrace.CondensedArtinSchreierIsotypicRecognition
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsCover
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.CoefficientLinear

noncomputable section

universe u v

open CategoryTheory Limits MonoidalCategory
open AlgebraicGeometry.ProEtale
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ArtinSchreierTrace

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
  [MonObj Λ] [IsCommMonObj Λ]

private abbrev CoeffModules (X : Scheme.{u}) :=
  Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)

local instance coefficientLinear (X : Scheme.{u}) :
    Linear (MonObj.Γ Λ) (CoeffModules Λ X) :=
  Mod.linearOfRingHom (MonObj.Γ.mapFunctor (upperStarFromPoint X) (R := Λ))

private abbrev CoeffPushforward {X : Scheme.{u}} (Y : Over X) :=
  (CondensedRing.lowerStar Λ Y.hom).obj (condensedUnit Λ Y.left)

attribute [local irreducible] CondensedRing.lowerStar CondensedRing.upperStar
  CondensedRing.upperStarComp CondensedRing.upperStarLowerStarAdjunction
attribute [local implicit_reducible] condensedUnit

private theorem scalarOnPushforward_eq_smul {X : Scheme.{u}} (Y : Over X)
    (a : MonObj.Γ Λ) :
    (CondensedRing.lowerStar Λ Y.hom).map
        (Mod.regularEndRingHom (MonObj.Γ.mapFunctorMonoidHom (upperStarFromPoint Y.left) a)).asHom =
      a • 𝟙 (CoeffPushforward Λ Y) := by
  let R := CondensedRing.lowerStar Λ Y.hom
  let N := condensedUnit Λ Y.left
  let : R.Linear (MonObj.Γ Λ) :=
    CondensedRing.linear_lowerStar Λ (RingHom.id (MonObj.Γ Λ)) Y.hom
  have h : (Mod.regularEndRingHom
      (MonObj.Γ.mapFunctorMonoidHom (upperStarFromPoint Y.left) a)).asHom = a • 𝟙 N :=
    Mod.regularEndRingHom_eq_smul
      (MonObj.Γ.mapFunctor (upperStarFromPoint Y.left) (R := Λ)) a
  calc
    _ = R.map (a • 𝟙 N) := congrArg R.map h
    _ = a • R.map (𝟙 N) := R.map_smul a _
    _ = _ := congrArg (fun t : R.obj N ⟶ R.obj N ↦ a • t) (R.map_id N)

private theorem projector_eq_actionProjector {X : Scheme.{u}} (Y : Over X)
    (G : Type v) [AddCommGroup G] [Fintype G] (σ : G → (Y ⟶ Y))
    (χ : AddChar G (MonObj.Γ Λ)) :
    condensedProjector Λ G Y σ χ =
      ArtinSchreierUnit.actionProjector (CoeffPushforward Λ Y)
        (fun a ↦ End.of (condensedPull Λ (σ a))) χ := by
  unfold condensedProjector ArtinSchreierUnit.actionProjector
  apply Finset.sum_congr rfl
  intro a _
  apply End.ext
  let r := Ring.inverse (Fintype.card G : MonObj.Γ Λ) * χ (-a)
  let P := CoeffPushforward Λ Y
  let d : P ⟶ P := condensedPull Λ (σ a)
  calc
    _ = d ≫ (r • 𝟙 P) :=
      congrArg (fun t : P ⟶ P ↦ d ≫ t) (scalarOnPushforward_eq_smul Λ Y r)
    _ = r • (d ≫ 𝟙 P) := Linear.comp_smul _ _ _ _ _ _
    _ = _ := congrArg (fun t : P ⟶ P ↦ r • t) (Category.comp_id d)

/-- The inclusion of a character projector image is an eigenmap for the deck action. -/
theorem condensedProjector_image_eigen {X : Scheme.{u}} (Y : Over X)
    (G : Type v) [AddCommGroup G] [Fintype G] (σ : G → (Y ⟶ Y))
    (hσ : ∀ a b, σ (a + b) = σ a ≫ σ b) (χ : AddChar G (MonObj.Γ Λ)) (b : G) :
    image.ι (condensedProjector Λ G Y σ χ).asHom ≫ condensedPull Λ (σ b) =
      χ b • image.ι (condensedProjector Λ G Y σ χ).asHom := by
  rw [← cancel_epi (factorThruImage _), image.fac_assoc, Linear.comp_smul, image.fac]
  rw [projector_eq_actionProjector Λ, ← End.smul_asHom]
  apply ArtinSchreierUnit.actionProjector_eigen
  intro a c
  apply End.ext
  rw [add_comm a c, hσ c a, condensedPull_comp]

private theorem whisker_app_map_comp
    {A B C : Type*} [Category A] [Category B] [Category C]
    {F : A ⥤ C} {G : A ⥤ B} {H : B ⥤ C} (α : F ⟶ G ⋙ H)
    {M N : A} {P : B} {Q : C} (i : M ⟶ N) (e : G.obj N ⟶ P) (a : H.obj P ⟶ Q) :
    F.map i ≫ α.app N ≫ H.map e ≫ a =
      α.app M ≫ H.map (G.map i ≫ e) ≫ a := by
  rw [← Category.assoc, α.naturality, Functor.comp_map, Category.assoc, ← Functor.map_comp_assoc]

private theorem sheetProjection_eq_counit {X T Y : Scheme.{u}} (x : T ⟶ X)
    (π : Y ⟶ X) (s : T ⟶ Y) (w : s ≫ π = x) :
    sheetProjection Λ π x s w =
      (CondensedRing.upperStarCongr Λ w.symm ≪≫
        CondensedRing.upperStarComp Λ s π).hom.app
          ((CondensedRing.lowerStar Λ π).obj (condensedUnit Λ Y)) ≫
        (CondensedRing.upperStar Λ s).map
          ((CondensedRing.upperStarLowerStarAdjunction Λ π).counit.app
            (condensedUnit Λ Y)) ≫
        (regularUnitIso Λ s).inv := by
  rw [sheetProjection, CondensedRing.stalkLowerStarProj_eq]
  simp only [Iso.trans_hom, NatTrans.comp_app, Category.assoc]

theorem condensedEvaluation_map_sheet {X T : Scheme.{u}} (x : T ⟶ X)
    {Y : Over X} (s : Over.mk x ⟶ Y) {F : CoeffModules Λ X}
    (i : F ⟶ CoeffPushforward Λ Y) :
    condensedEvaluation Λ x s i = (CondensedRing.upperStar Λ x).map i ≫
      sheetProjection Λ Y.hom x s.left (Over.w s) := by
  have h := condensedEvaluation_precomp Λ x s i (𝟙 (CoeffPushforward Λ Y))
  simpa only [Category.comp_id, condensedEvaluation_id_eq_sheetProjection] using h.symm

/-- Composing with a sheet projection evaluates the pulled-back adjoint of the map. -/
theorem map_comp_sheetProjection {X T Y : Scheme.{u}} (x : T ⟶ X)
    (π : Y ⟶ X) (s : T ⟶ Y) (w : s ≫ π = x)
    {F : CoeffModules Λ X}
    (i : F ⟶ (CondensedRing.lowerStar Λ π).obj (condensedUnit Λ Y)) :
    (CondensedRing.upperStar Λ x).map i ≫ sheetProjection Λ π x s w =
      (CondensedRing.upperStarCongr Λ w.symm ≪≫ CondensedRing.upperStarComp Λ s π).hom.app F ≫
        (CondensedRing.upperStar Λ s).map ((CondensedRing.upperStar Λ π).map i ≫
          (CondensedRing.upperStarLowerStarAdjunction Λ π).counit.app (condensedUnit Λ Y)) ≫
        (regularUnitIso Λ s).inv := by
  rw [sheetProjection_eq_counit Λ x π s w]
  exact whisker_app_map_comp _ i _ _

private theorem isIso_map_comp_sheetProjection {X T Y : Scheme.{u}} (x : T ⟶ X)
    (π : Y ⟶ X) (s : T ⟶ Y) (w : s ≫ π = x)
    {F : CoeffModules Λ X}
    (i : F ⟶ (CondensedRing.lowerStar Λ π).obj (condensedUnit Λ Y))
    [IsIso ((CondensedRing.upperStar Λ π).map i ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ π).counit.app (condensedUnit Λ Y))] :
    IsIso ((CondensedRing.upperStar Λ x).map i ≫ sheetProjection Λ π x s w) := by
  rw [map_comp_sheetProjection Λ x π s w i]
  infer_instance

/-- An invertible adjoint gives invertible evaluation at every map into the cover. -/
theorem isIso_condensedEvaluation_of_adjoint {X T : Scheme.{u}} (x : T ⟶ X)
    {Y : Over X} (s : Over.mk x ⟶ Y) {F : CoeffModules Λ X}
    (i : F ⟶ CoeffPushforward Λ Y)
    [IsIso ((CondensedRing.upperStar Λ Y.hom).map i ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ Y.hom).counit.app
        (condensedUnit Λ Y.left))] :
    IsIso (condensedEvaluation Λ x s i) := by
  rw [condensedEvaluation_map_sheet]
  exact isIso_map_comp_sheetProjection Λ x Y.hom s.left (Over.w s) i

/-- An invertible adjoint provides a trivialization at any chosen root. -/
def condensedRootEvaluationIso {X T : Scheme.{u}} (x : T ⟶ X)
    {Y : Over X} (s : Over.mk x ⟶ Y) {F : CoeffModules Λ X}
    (i : F ⟶ CoeffPushforward Λ Y)
    [IsIso ((CondensedRing.upperStar Λ Y.hom).map i ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ Y.hom).counit.app
        (condensedUnit Λ Y.left))] :
    (CondensedRing.upperStar Λ x).obj F ≅ condensedUnit Λ T :=
  haveI := isIso_condensedEvaluation_of_adjoint Λ x s i
  asIso (condensedEvaluation Λ x s i)

private theorem map_smul_comp {C D R : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [Ring R] [Linear R C] [Linear R D]
    (F : C ⥤ D) [F.Linear R] {M N P : C} {Q : D}
    (r : R) (i : M ⟶ N) (j : N ⟶ P) (e : F.obj P ⟶ Q) :
    F.map ((r • i) ≫ j) ≫ e = r • (F.map (i ≫ j) ≫ e) := by
  rw [Linear.smul_comp, Functor.map_smul, Linear.smul_comp]

private theorem condensedEvaluation_smul {X T : Scheme.{u}} (x : T ⟶ X)
    {Y : Over X} (s : Over.mk x ⟶ Y) {F : CoeffModules Λ X} (i : F ⟶ CoeffPushforward Λ Y)
    (a : MonObj.Γ Λ) :
    condensedEvaluation Λ x s (a • i) = a • condensedEvaluation Λ x s i := by
  let := ProEtale.condensedModulePullback_linear Λ x
  unfold condensedEvaluation
  exact map_smul_comp (CondensedRing.upperStar Λ x) a i (condensedPull Λ s) _

private theorem condensedEvaluation_comp_eq_smul {X T : Scheme.{u}} (x : T ⟶ X)
    {Y : Over X} (s : Over.mk x ⟶ Y) (σ : Y ⟶ Y)
    {F : CoeffModules Λ X} (i : F ⟶ CoeffPushforward Λ Y)
    (a : MonObj.Γ Λ) (hi : i ≫ condensedPull Λ σ = a • i) :
    condensedEvaluation Λ x (s ≫ σ) i = a • condensedEvaluation Λ x s i := by
  rw [condensedEvaluation_comp_cover, hi, condensedEvaluation_smul]

/-- Evaluating at a root translated by `b` multiplies the evaluation by `χ b`. -/
theorem condensedProjector_evaluation_eigen {X T : Scheme.{u}} (x : T ⟶ X)
    (Y : Over X) (s : Over.mk x ⟶ Y)
    (G : Type v) [AddCommGroup G] [Fintype G] (σ : G → (Y ⟶ Y))
    (hσ : ∀ a b, σ (a + b) = σ a ≫ σ b) (χ : AddChar G (MonObj.Γ Λ)) (b : G) :
    condensedEvaluation Λ x (s ≫ σ b) (image.ι (condensedProjector Λ G Y σ χ).asHom) =
      χ b • condensedEvaluation Λ x s (image.ι (condensedProjector Λ G Y σ χ).asHom) :=
  condensedEvaluation_comp_eq_smul Λ x s (σ b) _ (χ b)
    (condensedProjector_image_eigen Λ Y G σ hσ χ b)

/-- A character eigenmap with invertible adjoint identifies its domain with the projector
image when the cover is a finite étale surjection with transitive geometric fibres and
the order of the deck group is a unit in the global sections of the coefficient ring. -/
theorem isIso_condensedEigenmap_factor {X : Scheme.{u}} (Y : Over X)
    [IsFinite Y.hom] [Etale Y.hom] (hsurj : Function.Surjective Y.hom.base)
    (G : Type u) [AddCommGroup G] [Fintype G]
    (σ : Multiplicative G →* Aut Y) (χ : AddChar G (MonObj.Γ Λ))
    (hq : IsUnit (Fintype.card G : MonObj.Γ Λ))
    (htrans : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
      (s t : Spec (.of Ω) ⟶ Y.left), s ≫ Y.hom = t ≫ Y.hom →
        ∃ a : G, s = t ≫ (σ (Multiplicative.ofAdd a)).asIso.hom.left)
    {F : CoeffModules Λ X} (φ : F ⟶ CoeffPushforward Λ Y)
    (hφ : CondensedEigenmap Λ Y G σ χ φ) :
    IsIso (φ ≫ factorThruImage (condensedProjector Λ G Y
      (fun a ↦ (σ (Multiplicative.ofAdd a)).asIso.hom) χ).asHom) := by
  obtain ⟨U, hU⟩ := condensed_isotypic_recognition Λ Y hsurj G σ χ hq htrans φ hφ
  exact CondensedRing.isIso_of_isIso_upperStar_map_of_cover Λ _ U hU

end AlgebraicGeometry.ArtinSchreierTrace
