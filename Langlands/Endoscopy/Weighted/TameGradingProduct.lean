import Langlands.Endoscopy.Weighted.FacetFixedGradeProof
import Langlands.Endoscopy.Weighted.FacetRationalLift
import Langlands.Endoscopy.Weighted.RootLeading

/-! # Leading terms of products in the framed tame field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Henniart.Laumon

universe u v u'

variable {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F}

/-- A nonzero element and its inverse reduce to inverse factors at opposite depths. -/
private theorem reduce_mul_inv_at_opposite_depths {B : TameFrame A} (P : TameGrading B)
    {x : B.tameField} {a : ℚ} (hx : x ≠ 0)
    (ha : x ∈ P.graded.piece a) (hb : x⁻¹ ∈ P.graded.piece (-a)) :
    P.graded.reduce a ⟨x, ha⟩ * P.graded.reduce (-a) ⟨x⁻¹, hb⟩ = 1 := by
  rw [← P.reduce_mul ha hb]
  suffices ∀ (z : B.tameField) (_ : z = 1) (hz : z ∈ P.graded.piece (a + -a)),
      P.graded.reduce (a + -a) ⟨z, hz⟩ = 1 from this _ (mul_inv_cancel₀ hx) _
  rw [add_neg_cancel]
  rintro _ rfl _
  exact Facet.LiftGrade.reduce_one P

variable {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {A' : FieldFrame k L}
  {B : TameFrame A} {B' : TameFrame A'} {P : TameGrading B} {Q : TameGrading B'}

theorem SameGradedTerm.one : SameGradedTerm P.graded Q.graded 1 1 := by
  refine ⟨by rw [P.graded.val.map_one, Q.graded.val.map_one], fun r hx hy => ?_⟩
  have hr : r ≤ 0 := by
    have := (P.graded.mem_piece r 1).mp hx
    rw [P.graded.val.map_one] at this
    exact_mod_cast this
  rcases hr.lt_or_eq with hr | rfl
  · rw [(P.graded.ker_reduce r _).mpr (by rw [P.graded.val.map_one]; exact_mod_cast hr),
      (Q.graded.ker_reduce r _).mpr (by rw [Q.graded.val.map_one]; exact_mod_cast hr)]
  · rw [Facet.LiftGrade.reduce_one P, Facet.LiftGrade.reduce_one Q]

/-- Leading terms of products are products of leading terms. -/
theorem SameGradedTerm.mul {x x' : B.tameField} {y y' : B'.tameField}
    (h : SameGradedTerm P.graded Q.graded x y) (h' : SameGradedTerm P.graded Q.graded x' y') :
    SameGradedTerm P.graded Q.graded (x * x') (y * y') := by
  have hval : P.graded.val (x * x') = Q.graded.val (y * y') := by
    rw [P.graded.val.map_mul, Q.graded.val.map_mul, h.1, h'.1]
  refine ⟨hval, fun r hx hy => ?_⟩
  have hle : (r : WithTop ℚ) ≤ P.graded.val (x * x') := (P.graded.mem_piece r _).mp hx
  rcases hle.lt_or_eq with hlt | heq
  · rw [(P.graded.ker_reduce r _).mpr hlt, (Q.graded.ker_reduce r _).mpr (hval ▸ hlt)]
  · -- At the leading degree, both factors have finite valuations.
    rw [P.graded.val.map_mul] at heq
    obtain ⟨a, ha⟩ : ∃ a : ℚ, P.graded.val x = a := by
      cases hv : P.graded.val x with
      | top => rw [hv, top_add] at heq; exact absurd heq.symm WithTop.top_ne_coe
      | coe a => exact ⟨a, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : ℚ, P.graded.val x' = b := by
      cases hv : P.graded.val x' with
      | top => rw [hv, add_top] at heq; exact absurd heq.symm WithTop.top_ne_coe
      | coe b => exact ⟨b, rfl⟩
    rw [ha, hb, ← WithTop.coe_add, WithTop.coe_eq_coe] at heq
    subst heq
    have hxa : x ∈ P.graded.piece a := (P.graded.mem_piece a x).mpr ha.ge
    have hxb : x' ∈ P.graded.piece b := (P.graded.mem_piece b x').mpr hb.ge
    have hya : y ∈ Q.graded.piece a := (Q.graded.mem_piece a y).mpr (h.1 ▸ ha).ge
    have hyb : y' ∈ Q.graded.piece b := (Q.graded.mem_piece b y').mpr (h'.1 ▸ hb).ge
    rw [P.reduce_mul hxa hxb, Q.reduce_mul hya hyb,
      h.2 a hxa hya, h'.2 b hxb hyb]

/-- Leading terms of inverses are inverses of leading terms. -/
theorem SameGradedTerm.inv {x : B.tameField} {y : B'.tameField}
    (h : SameGradedTerm P.graded Q.graded x y) :
    SameGradedTerm P.graded Q.graded x⁻¹ y⁻¹ := by
  by_cases hx : x = 0
  · have hy : y = 0 := by
      have := h.1
      rw [hx, P.graded.val.map_zero] at this
      exact Q.graded.val.top_iff.mp this.symm
    rw [hx, hy, inv_zero, inv_zero]
    exact ⟨by rw [P.graded.val.map_zero, Q.graded.val.map_zero], fun r _ _ => by
      rw [(P.graded.ker_reduce r _).mpr (by rw [P.graded.val.map_zero]; exact WithTop.coe_lt_top r),
        (Q.graded.ker_reduce r _).mpr (by rw [Q.graded.val.map_zero]; exact WithTop.coe_lt_top r)]⟩
  have hy : y ≠ 0 := by
    intro hy
    have := h.1
    rw [hy, Q.graded.val.map_zero] at this
    exact hx (P.graded.val.top_iff.mp this)
  have hval : P.graded.val x⁻¹ = Q.graded.val y⁻¹ := by
    rw [P.graded.val.map_inv, Q.graded.val.map_inv, h.1]
  refine ⟨hval, fun r hr hr' => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : ℚ, P.graded.val x = a := by
    cases hv : P.graded.val x with
    | top => exact absurd (P.graded.val.top_iff.mp hv) hx
    | coe a => exact ⟨a, rfl⟩
  have hai : P.graded.val x⁻¹ = ((-a : ℚ) : WithTop ℚ) := by
    rw [P.graded.val.map_inv, ha]; rfl
  have hle : (r : WithTop ℚ) ≤ P.graded.val x⁻¹ := (P.graded.mem_piece r _).mp hr
  rcases hle.lt_or_eq with hlt | heq
  · rw [(P.graded.ker_reduce r _).mpr hlt, (Q.graded.ker_reduce r _).mpr (hval ▸ hlt)]
  rw [hai, WithTop.coe_eq_coe] at heq
  subst heq
  have hxa : x ∈ P.graded.piece a := (P.graded.mem_piece a x).mpr ha.ge
  have hya : y ∈ Q.graded.piece a := (Q.graded.mem_piece a y).mpr (h.1 ▸ ha).ge
  have e₁ := reduce_mul_inv_at_opposite_depths P hx hxa hr
  have e₂ := reduce_mul_inv_at_opposite_depths Q hy hya hr'
  rw [h.2 a hxa hya] at e₁
  exact (eq_inv_of_mul_eq_one_right e₁).trans (eq_inv_of_mul_eq_one_right e₂).symm

end Langlands.Endoscopy.Weighted
