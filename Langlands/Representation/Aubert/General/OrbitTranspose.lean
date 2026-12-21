import Langlands.Representation.Aubert.General.OrbitSections
import Langlands.Representation.Aubert.General.CompactQuotientNaturalDuality
import Langlands.Representation.Category.ContragredientAdjunction

/-! # Transposition of invariant forms on an induction–Jacquet term -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
open scoped Classical
open CategoryTheory MeasureTheory
universe uG uV

namespace Langlands.Aubert.General
open SmoothRep

section Forms
variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A B : SmoothRep.{0,uG,uV} ℂ G}

/-- Evaluation of an invariant bilinear form given as a map into the smooth dual. -/
def formValue (f : A ⟶ B.contragredient) (x : A) (y : B) : ℂ :=
  smoothDualPairing B.representation (hom f x) y

/-- Interchange the two variables of an invariant form. -/
def reverseForm (f : A ⟶ B.contragredient) : B ⟶ A.contragredient :=
  bidualHom B ≫ contragredientHom f

@[simp] theorem formValue_reverseForm (f : A ⟶ B.contragredient) (x : A) (y : B) :
    formValue (reverseForm f) y x = formValue f x y := rfl

theorem form_ext {f g : A ⟶ B.contragredient} (he : ∀ x y, formValue f x y = formValue g x y) : f = g := by
  apply hom_ext'
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact LinearMap.ext (he x)

@[simp] theorem reverseForm_reverseForm (f : A ⟶ B.contragredient) : reverseForm (reverseForm f) = f :=
  form_ext fun _ _ => rfl

@[simp] theorem formValue_add (f : A ⟶ B.contragredient) (x x' : A) (y : B) :
    formValue f (x + x') y = formValue f x y + formValue f x' y := by
  unfold formValue
  rw [map_add]
  rfl

@[simp] theorem formValue_zero (f : A ⟶ B.contragredient) (y : B) : formValue f 0 y = 0 := by
  unfold formValue
  rw [map_zero]
  rfl

end Forms

namespace OrbitTranspose
open Induction (LeftQuotient Region eval quotientMap)
open Jacquet.Localization (mk)

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {P M U : Subgroup G} (h : IsSemidirectDecomposition P M U)
  (hU : IsClosed (U : Set G)) (hδ : IsUnimodularModulus U hU)
  [CompactSpace (LeftQuotient P)]
  {A B : SmoothRep.{0,uG,max uG uV} ℂ G}

local notation "R" => jacquetFunctor h hU
local notation "I" => normalizedInductionFunctor h hU

/-- Transposition on the generating sections uses one common region on both sides. -/
def IsTranspose (f : (inductionJacquetFunctor.{uG,uV} h hU).obj A ⟶ B.contragredient) (g : (inductionJacquetFunctor.{uG,uV} h hU).obj B ⟶ A.contragredient) : Prop :=
  ∀ C (x : A) (y : B), formValue f (orbitSection.{uG,uV} h hU hδ A C x) y =
    formValue g (orbitSection.{uG,uV} h hU hδ B C y) x

theorem ext {f g : (inductionJacquetFunctor.{uG,uV} h hU).obj A ⟶ B.contragredient}
    (he : ∀ C (x : A) (y : B), formValue f (orbitSection.{uG,uV} h hU hδ A C x) y =
      formValue g (orbitSection.{uG,uV} h hU hδ A C x) y) : f = g := by
  apply form_ext
  intro v y
  exact orbitSection_induction.{uG,uV} h hU hδ A
    (fun w => formValue f w y = formValue g w y) (by simp)
    (fun w w' hw hw' => by simp only [formValue_add, hw, hw']) (fun C x => he C x y) v

variable {K : Subgroup G} [MeasurableSpace K] {μ : Measure K}
  {E : (normalizedInductionFunctor.{uG,max uG uV} h hU).op ⋙
      contragredientFunctor ≅ contragredientFunctor ⋙ normalizedInductionFunctor h hU}

/-- The form on the two normalized Jacquet modules obtained by first adjointness. -/
def coefficient (E : (normalizedInductionFunctor.{uG,max uG uV} h hU).op ⋙
      contragredientFunctor ≅ contragredientFunctor ⋙ normalizedInductionFunctor h hU)
    (f : (inductionJacquetFunctor.{uG,uV} h hU).obj A ⟶ B.contragredient) : (R).obj B ⟶ ((R).obj A).contragredient :=
  ofHom ((FirstAdjointness.equiv h hU hδ B ((R).obj A).contragredient)
    (hom (reverseForm f ≫ E.hom.app (Opposite.op ((R).obj A)))))

omit [CompactSpace (LeftQuotient P)] in
theorem coefficient_surjective (E : (normalizedInductionFunctor.{uG,max uG uV} h hU).op ⋙
      contragredientFunctor ≅ contragredientFunctor ⋙ normalizedInductionFunctor h hU)
    (b : (R).obj B ⟶ ((R).obj A).contragredient) :
    ∃ f : (inductionJacquetFunctor.{uG,uV} h hU).obj A ⟶ B.contragredient, coefficient h hU hδ E f = b := by
  let i : B ⟶ (I).obj ((R).obj A).contragredient := ofHom
    ((FirstAdjointness.equiv h hU hδ B ((R).obj A).contragredient).symm (hom b))
  refine ⟨reverseForm (i ≫ E.inv.app (Opposite.op ((R).obj A))), ?_⟩
  unfold coefficient
  rw [reverseForm_reverseForm, Category.assoc]
  erw [E.inv_hom_id_app, Category.comp_id]
  unfold i
  rw [hom_ofHom, LinearEquiv.apply_symm_apply, ofHom_hom]

theorem value_integral (hE : IsNaturalIntegralDuality h hU K μ E)
    (f : (inductionJacquetFunctor.{uG,uV} h hU).obj A ⟶ B.contragredient) (C : Region P) (x : A) (y : B) :
    formValue f (orbitSection.{uG,uV} h hU hδ A C x) y =
      ∫ k : K, if quotientMap P (k : G) ∈ C.val then
        formValue (coefficient h hU hδ E f)
          (mk B.representation U 1 (B.representation k y))
          (mk A.representation U 1 (A.representation k x)) else 0 ∂μ := by
  refine (hE ((R).obj A) (hom (reverseForm f) y) (orbitSection.{uG,uV} h hU hδ A C x)).trans ?_
  congr 1
  funext k
  rw [orbitSection_eval]
  split
  · let F : B ⟶ (I).obj ((R).obj A).contragredient := reverseForm f ≫ E.hom.app (Opposite.op ((R).obj A))
    have hk := FirstAdjointness.evaluation_translate h hU B ((R).obj A).contragredient (hom F) k y
    exact congrArg (fun z => smoothDualPairing ((R).obj A).representation z
      (mk A.representation U 1 (A.representation k x))) hk.symm
  · exact map_zero _

/-- Integral duality for induction gives a transpose of every invariant form. -/
theorem exists_transpose (hE : IsNaturalIntegralDuality h hU K μ E)
    (f : (inductionJacquetFunctor.{uG,uV} h hU).obj A ⟶ B.contragredient) : ∃ g, IsTranspose h hU hδ f g := by
  obtain ⟨g, hg⟩ := coefficient_surjective h hU hδ E (reverseForm (coefficient h hU hδ E f))
  refine ⟨g, ?_⟩
  intro C x y
  rw [value_integral h hU hδ hE f, value_integral h hU hδ hE g, hg]
  rfl

/-- A choice-free characterization of transposition by the orbit sections. -/
def equiv (hE : IsNaturalIntegralDuality h hU K μ E) :
    ((inductionJacquetFunctor.{uG,uV} h hU).obj A ⟶ B.contragredient) ≃ ((inductionJacquetFunctor.{uG,uV} h hU).obj B ⟶ A.contragredient) where
  toFun f := (exists_transpose h hU hδ hE f).choose
  invFun g := (exists_transpose h hU hδ hE g).choose
  left_inv f := by
    apply ext h hU hδ
    intro C x y
    exact ((exists_transpose h hU hδ hE _).choose_spec C y x).symm.trans
      ((exists_transpose h hU hδ hE f).choose_spec C x y).symm
  right_inv g := by
    apply ext h hU hδ
    intro C y x
    exact ((exists_transpose h hU hδ hE _).choose_spec C x y).symm.trans
      ((exists_transpose h hU hδ hE g).choose_spec C y x).symm

theorem equiv_spec (hE : IsNaturalIntegralDuality h hU K μ E) (f : (inductionJacquetFunctor.{uG,uV} h hU).obj A ⟶ B.contragredient) :
    IsTranspose h hU hδ f (equiv h hU hδ hE f) := (exists_transpose h hU hδ hE f).choose_spec

end OrbitTranspose
end Langlands.Aubert.General
