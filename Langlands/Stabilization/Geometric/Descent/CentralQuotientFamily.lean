import Langlands.Stabilization.Geometric.Descent.InducedFrameCocycle
import Langlands.Stabilization.Geometric.Descent.CentralQuotientFrame

/-! # The K-condition for a quotient by an induced central torus -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [CharZero F]

section Frame

variable {I : Type} {C : I → Component F} {f f' : Frame C}

/-- An inner change of frame preserves the class of each cochain after projection. -/
theorem sameImage_of_equivalent (h : f.Equivalent f') (i j : I)
    (c : Field.absoluteGaloisGroup F → (barSpec F ⟶ (C i).sc.X)) :
    Frame.SameImage (C i) c (f'.u i j) ↔ Frame.SameImage (C i) c (f.u i j) := by
  obtain ⟨g, -, hu⟩ := h
  have he (σ) : (C i).project (f'.u i j σ) =
      (C i).project (g i j) * (C i).project (f.u i j σ) *
        (galArrow σ ≫ (C i).project (g i j))⁻¹ := by
    rw [hu]
    simp only [Component.project, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨((C i).project (g i j))⁻¹ * a, fun σ => ?_⟩
    have ht := ha σ
    rw [he] at ht
    calc
      _ = ((C i).project (g i j))⁻¹ *
          ((C i).project (g i j) * (C i).project (f.u i j σ) *
            (galArrow σ ≫ (C i).project (g i j))⁻¹) *
          (galArrow σ ≫ (C i).project (g i j)) := by group
      _ = _ := by rw [ht, MonObj.comp_mul, GrpObj.comp_inv]; group
  · rintro ⟨a, ha⟩
    refine ⟨(C i).project (g i j) * a, fun σ => ?_⟩
    rw [he, ha, MonObj.comp_mul]
    group

/-- The full frame class satisfies the K-condition as soon as one member does. -/
theorem isK_of_equivalent (h : f.Equivalent f') (hf : f.IsK) : f'.IsK := by
  constructor
  · obtain ⟨g, -, hu⟩ := h
    intro i j
    refine ⟨f'.locallyConstant i j, fun σ τ => ?_⟩
    rw [hu, hu, hu, (hf.1 i j).2, show galArrow (σ * τ) = galArrow σ ≫ galArrow τ from
      GroupScheme.GaloisCocycle.arrow_mul F (AlgebraicClosure F) σ τ]
    simp only [MonObj.comp_mul, GrpObj.comp_inv, Category.assoc]
    group
  · intro i c hc
    obtain ⟨j, hj, hu⟩ := hf.2 i c hc
    exact ⟨j, (sameImage_of_equivalent h i j c).mpr hj,
      fun k hk => hu k ((sameImage_of_equivalent h i k c).mp hk)⟩

end Frame

namespace QuotientFrame

variable {H : MultipleGroup F} (W : CentralTorus H)

/-- Descending the frame retains the same enumeration of the image in cohomology. -/
theorem frame_isK {f : Frame H.component} (hf : f ∈ H.frames) (h : f.IsK) :
    (frame W hf).IsK := by
  refine ⟨h.1, ?_⟩
  intro i c hc
  obtain ⟨j, hj, hu⟩ := h.2 i c hc
  exact ⟨j, ((quotientAt W i).sameImage_iff hc (h.1 i j)).mpr hj,
    fun k hk => hu k (((quotientAt W i).sameImage_iff hc (h.1 i k)).mp hk)⟩

theorem isK (h : H.IsK) : (multiple W).IsK := by
  intro f hf
  have hf₀ := H.isClass.choose_spec.1
  exact isK_of_equivalent hf (frame_isK W hf₀ (h _ hf₀))

/-- Quotient K-family with the original component indices and simply connected groups. -/
def family {G : KFamily F} (Z : CentralTorus G.toMultipleGroup) : KFamily F :=
  ⟨multiple Z, isK Z G.isK⟩

end QuotientFrame

end Langlands.Stabilization.Geometric.Descent
