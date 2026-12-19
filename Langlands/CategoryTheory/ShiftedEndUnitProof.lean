import Langlands.CategoryTheory.ShiftedEndUnit
import Langlands.CategoryTheory.ShiftedEndProof

/-! # The central action of ordinary endomorphisms of the tensor unit -/

noncomputable section

open CategoryTheory MonoidalCategory

universe u v u' v'

namespace Langlands.CategoryTheory

namespace ShiftedEnd

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasShift C ℤ] [HasShift D ℤ] [∀ i : ℤ, (shiftFunctor C i).Additive]
  [∀ i : ℤ, (shiftFunctor D i).Additive] {X : C} {Y : D}

lemma incl_mul_comp {i j k : ℤ} (x : ShiftedHom X X i) (y : ShiftedHom X X j) (h : i + j = k) :
    incl X i x * incl X j y = incl X k (y.comp x h) := by
  subst k
  exact incl_mul _ _ x y

lemma incl_mul_degreeZero (s : End X) (i : ℤ) (x : ShiftedHom X X i) :
    incl X i x * degreeZero X s = incl X i (s.asHom ≫ x) := by
  change incl X i x * incl X 0 (.mk₀ 0 rfl s.asHom) = _
  rw [incl_mul_comp _ _ (add_zero i), ShiftedHom.mk₀_comp]

lemma degreeZero_mul_incl (s : End X) (i : ℤ) (x : ShiftedHom X X i) :
    degreeZero X s * incl X i x = incl X i (x ≫ s.asHom⟦i⟧') := by
  change incl X 0 (.mk₀ 0 rfl s.asHom) * incl X i x = _
  rw [incl_mul_comp _ _ (zero_add i), ShiftedHom.comp_mk₀]

lemma map_degreeZero (F : C ⥤ D) [F.Additive] [F.CommShift ℤ] (e : F.obj X ≅ Y) (s : End X) :
    map F e (degreeZero X s) = degreeZero Y (.of (e.inv ≫ F.map s.asHom ≫ e.hom)) := by
  change map F e (incl X 0 (.mk₀ 0 rfl s.asHom)) =
    incl Y 0 (.mk₀ 0 rfl (e.inv ≫ F.map s.asHom ≫ e.hom))
  rw [map_incl, ShiftedHom.map_mk₀, ShiftedHom.mk₀, ShiftedHom.mk₀, Category.assoc,
    Category.assoc, Category.assoc, ← NatTrans.naturality]
  rfl

variable [MonoidalCategory C] [((curriedTensor C).obj (𝟙_ C)).CommShift ℤ]
  [NatTrans.CommShift (leftUnitorNatTrans C) ℤ]
  (s : End (𝟙_ C)) [NatTrans.CommShift ((curriedTensor C).map s.asHom) ℤ]

omit [Preadditive C] [∀ i : ℤ, (shiftFunctor C i).Additive] in
lemma unit_naturality (i : ℤ) (x : ShiftedHom (𝟙_ C) (𝟙_ C) i) :
    s.asHom ≫ x = x ≫ s.asHom⟦i⟧' := by
  let e : (curriedTensor C).obj (𝟙_ C) ≅ 𝟭 C := leftUnitorNatIso C
  have : NatTrans.CommShift e.hom ℤ := inferInstanceAs (NatTrans.CommShift (leftUnitorNatTrans C) ℤ)
  let a : 𝟭 C ⟶ 𝟭 C := e.inv ≫ (curriedTensor C).map s.asHom ≫ e.hom
  have : NatTrans.CommShift a ℤ := by unfold a; infer_instance
  have h₁ : a.app (𝟙_ C) = s.asHom := by
    change (λ_ (𝟙_ C)).inv ≫ s.asHom ▷ (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom = _
    rw [unitors_inv_equal, unitors_equal, rightUnitor_naturality, Iso.inv_hom_id_assoc]
  have h₂ : a.app ((𝟙_ C)⟦i⟧) = s.asHom⟦i⟧' := by
    have h := a.shift_app_comm i (𝟙_ C)
    erw [h₁, Functor.commShiftIso_id_hom_app, Category.id_comp, Category.comp_id] at h
    exact h.symm
  simpa only [h₁, h₂, Functor.id_map] using (a.naturality x).symm

lemma degreeZero_commute (x : ShiftedEnd (𝟙_ C)) : Commute (degreeZero (𝟙_ C) s) x := by
  induction x using DirectSum.induction_on with
  | zero => exact Commute.zero_right _
  | of i x =>
    change degreeZero (𝟙_ C) s * incl _ i x = incl _ i x * degreeZero (𝟙_ C) s
    rw [degreeZero_mul_incl, incl_mul_degreeZero, unit_naturality]
  | add x y hx hy => exact hx.add_right hy

end ShiftedEnd

open ShiftedEnd

/-- The tensor unit gives a central degree-zero action on its shifted endomorphisms. -/
theorem shiftedEndUnit : ShiftedEndUnitStatement.{u,v,u',v'} := by
  intro C _ _ _ _
  refine ⟨fun _ s i x => ⟨incl_mul_degreeZero s i x, degreeZero_mul_incl s i x⟩,
    fun _ _ _ _ _ _ _ F _ _ e s => map_degreeZero F e s, ?_⟩
  intro _ _ _ s _
  exact ⟨unit_naturality s, degreeZero_commute s⟩

end Langlands.CategoryTheory
