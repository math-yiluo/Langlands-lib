import Langlands.Correspondence.Laumon.CondensedCharacterCoverAdjoint
import Langlands.Correspondence.Laumon.FieldMonodromyArtinSchreier

/-!
# Field monodromy of a character summand of a cover

The trivialization of a character summand at a root is its evaluation at that root.
Translation of the root multiplies this evaluation by the chosen character. Thus a
Galois element moving the root by a deck transformation acts by the inverse character
on the line.
-/

noncomputable section

set_option quotPrecheck false

universe u v

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.ProEtale
open AlgebraicGeometry.ArtinSchreierTrace
open scoped CategoryTheory.Obj AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

attribute [-instance] InternalAbelianSheafModule.comparison_essentiallySmall
  CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
  ModuleRingedComparison.internalPullMonoidal
namespace Langlands.Henniart.Laumon

section Evaluation

attribute [local implicit_reducible] condensedUnit

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X : Scheme.{u}} (Q : Over X) (A : Type v) [AddCommGroup A] [Fintype A]
  (d : A → (Q ⟶ Q)) (χ : AddChar A (MonObj.Γ Λ))

local notation "L" => image (condensedProjector Λ A Q d χ).asHom
local notation "i" => image.ι (condensedProjector Λ A Q d χ).asHom

/-- Evaluation of the character line at a geometric root. -/
def characterCoverStalkChart {P : Scheme.{u}} (y : P ⟶ X) (w : P ⟶ Q.left) (hw : w ≫ Q.hom = y) :
    (CondensedRing.upperStar Λ y).obj L ⟶ Mod.regular (condensedRingObj Λ P) :=
  (CondensedRing.upperStar Λ y).map i ≫ condensedRegularSheetProjection Λ Q.hom y w hw

private theorem condensedRegularSheetProjection_eq_sheetProjection {P Y X : Scheme.{u}}
    (π : Y ⟶ X) (y : P ⟶ X) (w : P ⟶ Y) (hw : w ≫ π = y) :
    condensedRegularSheetProjection Λ π y w hw = sheetProjection Λ π y w hw := by
  unfold condensedRegularSheetProjection sheetProjection ArtinSchreierTrace.regularUnitIso
  rfl

private theorem characterCoverStalkChart_eq_evaluation {P : Scheme.{u}} (y : P ⟶ X)
    (w : P ⟶ Q.left) (hw : w ≫ Q.hom = y) :
    characterCoverStalkChart Λ Q A d χ y w hw =
      condensedEvaluation Λ y (Over.homMk w hw : Over.mk y ⟶ Q) i := by
  unfold characterCoverStalkChart
  rw [condensedRegularSheetProjection_eq_sheetProjection Λ]
  exact (condensedEvaluation_map_sheet Λ y (Over.homMk w hw) i).symm

private theorem characterCoverStalkChart_congr {P : Scheme.{u}} (y : P ⟶ X)
    {w w' : P ⟶ Q.left} (e : w = w') (hw : w ≫ Q.hom = y) (hw' : w' ≫ Q.hom = y) :
    characterCoverStalkChart Λ Q A d χ y w hw = characterCoverStalkChart Λ Q A d χ y w' hw' := by
  subst e
  rfl

private theorem characterCoverStalkChart_comp_left {P P' : Scheme.{u}} (σ : P' ⟶ P) (y : P ⟶ X)
    (w : P ⟶ Q.left) (hw : w ≫ Q.hom = y) :
    characterCoverStalkChart Λ Q A d χ (σ ≫ y) (σ ≫ w) (by rw [Category.assoc, hw]) =
      (CondensedRing.upperStarComp Λ σ y).hom.app L ≫
        (CondensedRing.upperStar Λ σ).map (characterCoverStalkChart Λ Q A d χ y w hw) ≫
        (condensedRegularPullbackIso Λ σ).hom := by
  let j : L ⟶ (CondensedRing.lowerStar Λ Q.hom).obj (Mod.regular (condensedRingObj Λ Q.left)) := i
  have h := (CondensedRing.upperStarComp Λ σ y).hom.naturality j
  simp only [Functor.comp_map] at h
  unfold characterCoverStalkChart
  rw [condensedRegularSheetProjection_comp_left Λ, Functor.map_comp, Category.assoc]
  exact (reassoc_of% h) _

private theorem characterCoverStalkChart_translate
    (hd : ∀ a b, d (a + b) = d a ≫ d b) {P : Scheme.{u}} (y : P ⟶ X)
    (w : P ⟶ Q.left) (hw : w ≫ Q.hom = y) (a : A) :
    let := Mod.linearOfRingHom (MonObj.Γ.mapFunctor (upperStarFromPoint P) (R := Λ))
    characterCoverStalkChart Λ Q A d χ y (w ≫ (d a).left)
      (by rw [Category.assoc, Over.w, hw]) =
        χ a • characterCoverStalkChart Λ Q A d χ y w hw := by
  let := Mod.linearOfRingHom (MonObj.Γ.mapFunctor (upperStarFromPoint P) (R := Λ))
  rw [characterCoverStalkChart_eq_evaluation, characterCoverStalkChart_eq_evaluation]
  let s : Over.mk y ⟶ Q := Over.homMk w hw
  have hw' : (w ≫ (d a).left) ≫ Q.hom = y := by rw [Category.assoc, Over.w, hw]
  have he : (Over.homMk (w ≫ (d a).left) (show (w ≫ (d a).left) ≫ Q.hom =
        (Over.mk y).hom from hw') : Over.mk y ⟶ Q) = s ≫ d a := by
    apply Over.OverMorphism.ext
    rfl
  rw [he]
  exact condensedProjector_evaluation_eigen Λ y Q s A d hd χ a

/-- A split root cover gives an invertible stalk chart, by evaluation at the identity
sheet over the cover followed by pullback to the chosen root. -/
theorem isIso_characterCoverStalkChart_of_coverAdjoint {P : Scheme.{u}} (y : P ⟶ X)
    (w : P ⟶ Q.left) (hw : w ≫ Q.hom = y)
    (hi : IsIso ((CondensedRing.upperStar Λ Q.hom).map i ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ Q.hom).counit.app (condensedUnit Λ Q.left))) :
    IsIso (characterCoverStalkChart Λ Q A d χ y w hw) := by
  rw [characterCoverStalkChart_eq_evaluation Λ]
  have := hi
  exact isIso_condensedEvaluation_of_adjoint Λ y (Over.homMk w hw) i

private theorem upperStarEqToIso_hom_app_comp_characterCoverStalkChart {P : Scheme.{u}}
    {y₁ y₂ : P ⟶ X} (e : y₁ = y₂) (w : P ⟶ Q.left) (hw : w ≫ Q.hom = y₂) :
    (CondensedRing.upperStarEqToIso Λ e).hom.app L ≫
        characterCoverStalkChart Λ Q A d χ y₂ w hw =
      characterCoverStalkChart Λ Q A d χ y₁ w (hw.trans e.symm) := by
  subst e
  simp [CondensedRing.upperStarEqToIso_hom_app]

/-- Trivialize the stalk of a pullback of the character sheaf using a chosen root. -/
def characterCoverPullbackChart {P X' : Scheme.{u}} (x : P ⟶ X') (h' : X' ⟶ X)
    (w : P ⟶ Q.left) (hw : w ≫ Q.hom = x ≫ h') :
    (CondensedRing.upperStar Λ x).obj ((CondensedRing.upperStar Λ h').obj L) ⟶
      Mod.regular (condensedRingObj Λ P) :=
  (CondensedRing.upperStarComp Λ x h').inv.app L ≫
    characterCoverStalkChart Λ Q A d χ (x ≫ h') w hw

private theorem characterCoverGalois_comp_chart
    (hzero : d 0 = 𝟙 _) (hadd : ∀ a b, d (a + b) = d a ≫ d b)
    {P X' : Scheme.{u}} (σ : P ⟶ P) (x : P ⟶ X') (h : σ ≫ x = x) (h' : X' ⟶ X)
    (w : P ⟶ Q.left) (hw : w ≫ Q.hom = x ≫ h') (a : A) (ha : σ ≫ w = w ≫ (d a).left)
    (τ : CondensedRing.upperStar Λ σ ≅ 𝟭 _)
    (hτ : τ.inv.app (Mod.regular (condensedRingObj Λ P)) ≫
      (condensedRegularPullbackIso Λ σ).hom = 𝟙 _) :
    let := Mod.linearOfRingHom (MonObj.Γ.mapFunctor (upperStarFromPoint P) (R := Λ))
    (τ.inv.app ((CondensedRing.upperStar Λ x).obj ((CondensedRing.upperStar Λ h').obj L)) ≫
        (CondensedRing.upperStarComp Λ σ x).inv.app ((CondensedRing.upperStar Λ h').obj L) ≫
        (CondensedRing.upperStarEqToIso Λ h).hom.app ((CondensedRing.upperStar Λ h').obj L)) ≫
      characterCoverPullbackChart Λ Q A d χ x h' w hw =
        χ (-a) • characterCoverPullbackChart Λ Q A d χ x h' w hw := by
  let := Mod.linearOfRingHom (MonObj.Γ.mapFunctor (upperStarFromPoint P) (R := Λ))
  have hy : σ ≫ x ≫ h' = x ≫ h' := by rw [← Category.assoc, h]
  have hw' : (σ ≫ w) ≫ Q.hom = σ ≫ x ≫ h' := by rw [Category.assoc, hw]
  have hroot : (σ ≫ w) ≫ (d (-a)).left = w := by
    have hdeck : (d a).left ≫ (d (-a)).left = 𝟙 Q.left := by
      change (d a ≫ d (-a)).left = _
      rw [← hadd, add_neg_cancel, hzero]
      rfl
    rw [ha, Category.assoc, hdeck, Category.comp_id]
  have hchart : characterCoverStalkChart Λ Q A d χ (σ ≫ x ≫ h') w (hw.trans hy.symm) =
      χ (-a) • ((CondensedRing.upperStarComp Λ σ (x ≫ h')).hom.app L ≫
        (CondensedRing.upperStar Λ σ).map
          (characterCoverStalkChart Λ Q A d χ (x ≫ h') w hw) ≫
        (condensedRegularPullbackIso Λ σ).hom) := by
    rw [characterCoverStalkChart_congr Λ Q A d χ (σ ≫ x ≫ h') hroot.symm _
      (by rw [Category.assoc, Over.w, hw']),
      characterCoverStalkChart_translate Λ Q A d χ hadd _ _ hw']
    congr 1
    exact characterCoverStalkChart_comp_left Λ Q A d χ σ (x ≫ h') w hw
  have hn := τ.inv.naturality (characterCoverPullbackChart Λ Q A d χ x h' w hw)
  simp only [Functor.id_obj, Functor.id_map] at hn
  unfold characterCoverPullbackChart at hn ⊢
  simp only [Category.assoc]
  rw [upperStarEqToIso_hom_app_comp_upperStarComp_inv_app_assoc,
    upperStarComp_inv_app_comp_upperStarComp_inv_app_assoc,
    upperStarCongr_hom_app_comp_upperStarEqToIso_hom_app_assoc,
    upperStarEqToIso_hom_app_comp_characterCoverStalkChart Λ, hchart,
    Linear.comp_smul, Linear.comp_smul, Linear.comp_smul, Iso.inv_hom_id_app_assoc,
    ← Functor.map_comp_assoc, ← reassoc_of% hn, hτ]
  simp only [Functor.id_obj, Category.comp_id]

end Evaluation

section Galois

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} (Q : Over X) (A : Type v) [AddCommGroup A]
  [Fintype A] (d : A → (Q ⟶ Q)) (χ : AddChar A (PadicAlgCl ℓ))

set_option hygiene false in
local notation "Λ" => Profinite.padicAlgClRingObj.{u} ℓ
set_option hygiene false in
local notation "χΛ" => (Profinite.PadicAlgCl.constRingHom.{u} ℓ).toMonoidHom.compAddChar χ
set_option hygiene false in
local notation "L" => image (condensedProjector Λ A Q d χΛ).asHom

/-- **The trace of the Galois action on a stalk of a pulled-back character summand.** Let
`x : Spec Ω ⟶ X'` be a separably closed point fixed by `σ`, let `τ : σ^* ≅ 𝟭` agree at the
regular module with the comparison of regular modules (`τ.inv` followed by the forward comparison
is the identity), and let `M ≅ h'^* L` for the
`χ`-summand `L` of the cover `Q`. If `σ` moves a root `w` of the cover over `x ≫ h'` by the
deck transformation `d a`, and the cover adjoint of `L` is invertible (so evaluation at `w` is
invertible), then the categorical trace of
the Galois action on `x^* M` is `χ (-a)` under `End (𝟙_) ≅ ℚ̄_ℓ`. -/
theorem endTensorUnitRingEquiv_traceOrZero_galoisUpperStarEnd_characterCover
    (hzero : d 0 = 𝟙 _) (hadd : ∀ a b, d (a + b) = d a ≫ d b)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] {X' : Scheme.{u}}
    (σ : Spec (.of Ω) ⟶ Spec (.of Ω)) (x : Spec (.of Ω) ⟶ X') (h : σ ≫ x = x)
    (τ : CondensedRing.upperStar Λ σ ≅ 𝟭 _)
    (hτ : τ.inv.app (Mod.regular (condensedRingObj Λ (Spec (.of Ω)))) ≫
      (condensedRegularPullbackIso Λ σ).hom = 𝟙 _)
    (h' : X' ⟶ X) (w : Spec (.of Ω) ⟶ Q.left) (hw : w ≫ Q.hom = x ≫ h')
    (hi : IsIso ((CondensedRing.upperStar Λ Q.hom).map
      (image.ι (condensedProjector Λ A Q d χΛ).asHom) ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ Q.hom).counit.app (condensedUnit Λ Q.left)))
    (a : A) (ha : σ ≫ w = w ≫ (d a).left)
    {M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X') Ab.{u + 1}) (condensedRingObj Λ X')}
    (α : M ≅ (CondensedRing.upperStar Λ h').obj L) :
    CondensedRing.endTensorUnitRingEquiv ℓ Ω
      (traceOrZero (galoisUpperStarEnd σ x h τ M (𝟙 M))) = χ (-a) := by
  let := Mod.linearOfRingHom (MonObj.Γ.mapFunctor (upperStarFromPoint (Spec (.of Ω))) (R := Λ))
  have hiso := isIso_characterCoverStalkChart_of_coverAdjoint Λ Q A d χΛ (x ≫ h') w hw hi
  set Θ₀ := characterCoverPullbackChart Λ Q A d χΛ x h' w hw
  have : IsIso Θ₀ := by
    unfold Θ₀ characterCoverPullbackChart
    infer_instance
  let Θ : (CondensedRing.upperStar Λ x).obj M ≅ 𝟙_ _ :=
    (CondensedRing.upperStar Λ x).mapIso α ≪≫ asIso Θ₀
  have key := characterCoverGalois_comp_chart Λ Q A d χΛ hzero hadd σ x h h' w hw a ha τ hτ
  have key' : galoisUpperStarEnd σ x h τ _ (𝟙 _) ≫ Θ₀ = χΛ (-a) • Θ₀ := by
    simpa only [galoisUpperStarEnd, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.assoc] using key
  have hT : Θ.inv ≫ galoisUpperStarEnd σ x h τ M (𝟙 M) ≫ Θ.hom =
      (Mod.regularEndRingHom (CondensedRing.constRingHom Λ (Profinite.PadicAlgCl.constRingHom ℓ)
        (Spec (.of Ω)) (χ (-a)))).asHom := by
    refine Eq.trans ?_ (Mod.regularEndRingHom_eq_smul
      (MonObj.Γ.mapFunctor (upperStarFromPoint (Spec (.of Ω))) (R := Λ)) (χΛ (-a))).symm
    simp only [Θ, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv,
      asIso_hom, asIso_inv, Category.assoc]
    rw [reassoc_of% galoisUpperStarEnd_id_comp_map σ x h τ α.hom, key', Linear.comp_smul,
      Linear.comp_smul, ← Functor.map_comp_assoc, α.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Linear.comp_smul, IsIso.inv_hom_id]
    rfl
  rw [traceOrZero_eq_of_conj_tensorUnit _ Θ _ hT]
  have hc := endTensorUnitRingEquiv_adicSheafEquivCondensedMod_map_smul ℓ Ω (χ (-a))
  rw [adicSheafEquivCondensedModUnitIso_inv_comp_map_smul_comp_hom] at hc
  exact hc

end Galois

section Field

variable {ℓ : ℕ} [Fact ℓ.Prime] {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
  [IsSepClosure K Ω] {X : Scheme.{u}} (Q : Over X) (A : Type v) [AddCommGroup A] [Fintype A]
  (d : A → (Q ⟶ Q)) (χ : AddChar A (PadicAlgCl ℓ))

set_option hygiene false in
local notation "Λ" => Profinite.padicAlgClRingObj.{u} ℓ
set_option hygiene false in
local notation "χΛ" => (Profinite.PadicAlgCl.constRingHom.{u} ℓ).toMonoidHom.compAddChar χ
set_option hygiene false in
local notation "L" => image (condensedProjector Λ A Q d χΛ).asHom
set_option hygiene false in
local notation "x" => fieldGeometricPoint K Ω

variable (hzero : d 0 = 𝟙 _) (hadd : ∀ a b, d (a + b) = d a ≫ d b)
  (V : LisseSheaf ℓ (Spec (.of K))) (h' : Spec (.of K) ⟶ X)
  (α : (adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.obj V.obj ≅
    (CondensedRing.upperStar Λ h').obj L)
  (w : Spec (.of (AlgebraicClosure Ω)) ⟶ Q.left) (hw : w ≫ Q.hom = x ≫ h')
  (hi : IsIso ((CondensedRing.upperStar Λ Q.hom).map
    (image.ι (condensedProjector Λ A Q d χΛ).asHom) ≫
    (CondensedRing.upperStarLowerStarAdjunction Λ Q.hom).counit.app (condensedUnit Λ Q.left)))

include hzero hadd α hw hi

set_option maxHeartbeats 800000 in
private theorem trace_fieldMonodromy_characterCover (σ : Gal(Ω/K)) (a : A)
    (ha : (fieldGaloisSpecIso σ).hom ≫ w = w ≫ (d a).left) :
    LinearMap.trace (PadicAlgCl ℓ) _ (fieldMonodromy ℓ K Ω V σ) = χ (-a) := by
  have key := endTensorUnitRingEquiv_traceOrZero_galoisUpperStarEnd_characterCover Q A d χ
    hzero hadd (fieldGaloisSpecIso σ).hom x (fieldGaloisSpecIso_over σ)
    (CondensedRing.upperStarIsoIdOfIsSepClosed Λ (fieldGaloisSpecIso σ).hom)
    (upperStarIsoIdOfIsSepClosed_inv_app_regular (ℓ := ℓ) (fieldGaloisSpecIso σ).hom)
    h' w hw hi a ha α
  rw [trace_fieldMonodromy, key]

set_option maxHeartbeats 600000 in
/-- A pulled-back character summand has rank one. If a Galois element translates its
chosen root by `a`, the element acts on its stalk by the scalar `χ (-a)`. -/
theorem fieldMonodromy_characterCover :
    Module.finrank (PadicAlgCl ℓ) (LisseMonodromy.StalkSpace x V) = 1 ∧
      ∀ (σ : Gal(Ω/K)) (a : A), (fieldGaloisSpecIso σ).hom ≫ w = w ≫ (d a).left →
        fieldMonodromy ℓ K Ω V σ = χ (-a) • LinearMap.id := by
  have ht := trace_fieldMonodromy_characterCover Q A d χ hzero hadd V h' α w hw hi
  have he : (fieldGaloisSpecIso (1 : Gal(Ω/K))).hom ≫ w = w ≫ (d 0).left := by
    have h1 : (fieldGaloisSpecIso (1 : Gal(Ω/K))).hom = 𝟙 _ := by
      simp only [fieldGaloisSpecIso, map_one]
      change Spec.map (CommRingCat.ofHom (RingHom.id _)) = _
      rw [CommRingCat.ofHom_id, Spec.map_id]
    rw [h1, hzero]
    exact (Category.id_comp w).trans (Category.comp_id w).symm
  have h1 := ht 1 0 he
  rw [map_one, LinearMap.trace_one, neg_zero, AddChar.map_zero_eq_one] at h1
  have hr : Module.finrank (PadicAlgCl ℓ) (LisseMonodromy.StalkSpace x V) = 1 := by exact_mod_cast h1
  refine ⟨hr, fun σ a ha => ?_⟩
  obtain ⟨b, hb, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hr (fieldMonodromy ℓ K Ω V σ)
  have hσ := ht σ a ha
  rw [hb, map_smul, LinearMap.trace_id, hr, Nat.cast_one, smul_eq_mul, mul_one] at hσ
  rw [hb, hσ]

end Field

end Langlands.Henniart.Laumon
