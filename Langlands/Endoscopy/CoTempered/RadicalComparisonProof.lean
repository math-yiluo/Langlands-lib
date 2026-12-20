import Langlands.Endoscopy.CoTempered.RadicalComparison

/-! # Comparing the two radical quotients by their common representatives -/

namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Aubert.General GenericIntertwining MeasureTheory

universe g x

/-- The maximal radical represents the refined left cosets uniquely. Its inclusion
identifies the quotients and transports measures given by compatible coordinates. -/
theorem radicalComparison : RadicalComparisonStatement.{g,x} := by
  intro G _ _ _ _ P M N D R
  have hN : N ≤ R.fine.N := NestedParabolic.unipotent_le R.fine.radical
  have hP : R.fine.N ≤ P := R.fine.split.unipotent_le.trans R.fine.parabolic_le
  let i := Subgroup.inclusion hN
  let j := Subgroup.inclusion hP
  have hi : Continuous i := (continuous_subtype_val : Continuous fun n : N => (n : G)).subtype_mk _
  have hj : Continuous j :=
    (continuous_subtype_val : Continuous fun y : R.fine.N => (y : G)).subtype_mk _
  have hm : movedRadical N R.w ≤ movedRadical R.fine.N R.w := Subgroup.comap_mono hN
  let f : R.maximalDomain → R.refinedDomain := Quotient.map' i (by
    intro a b hab
    rw [QuotientGroup.rightRel_apply] at hab ⊢
    exact hm (show (b : G) * (a : G)⁻¹ ∈ movedRadical N R.w from hab))
  have hsame (n : N) (y : R.fine.N) (h : R.Same n y) :
      f (Quotient.mk _ n) = Quotient.mk _ y :=
    Quotient.sound (QuotientGroup.rightRel_apply.mpr (R.positive h))
  -- Disjointness separates representatives from the maximal radical.
  have unique : Function.Injective (fun n : N => f (Quotient.mk _ n)) := by
    intro a b hab
    change (Quotient.mk _ (i a) : R.refinedDomain) = Quotient.mk _ (i b) at hab
    have h : i b * (i a)⁻¹ ∈ (movedRadical R.fine.N R.w).subgroupOf R.fine.N :=
      QuotientGroup.rightRel_apply.mp (Quotient.exact hab)
    exact Subtype.ext (mul_inv_eq_one.mp (Subgroup.disjoint_def.mp R.opposite
      (N.mul_mem b.property (N.inv_mem a.property)) h)).symm
  -- Remove the inner radical on the left using the outer projection.
  let r : R.fine.N → N := fun y => ⟨_, D.split.projection_inv_mul_mem (j y)⟩
  have hr : Continuous r :=
    ((continuous_subtype_val.comp (D.continuous.comp hj)).inv.mul continuous_subtype_val).subtype_mk _
  have rep (y : R.fine.N) : f (Quotient.mk _ (r y)) = Quotient.mk _ y := by
    apply hsame
    change (y : G) * ((D.split.projection (j y) : G)⁻¹ * (y : G))⁻¹ ∈ M ⊓ R.fine.N
    rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]
    exact ⟨(D.split.projection (j y)).property,
      NestedParabolic.projection_mem D.split hP R.fine.radical y⟩
  let k : R.refinedDomain → R.maximalDomain := Quotient.map' r (by
    intro a b hab
    have h : r a = r b := unique ((rep a).trans ((Quotient.sound hab).trans (rep b).symm))
    rw [h, QuotientGroup.rightRel_apply, mul_inv_cancel]
    exact Subgroup.one_mem _)
  let e : R.maximalDomain ≃ₜ R.refinedDomain :=
    { toFun := f
      invFun := k
      left_inv := by
        intro q
        induction q using Quotient.inductionOn with
        | h n => exact congrArg (Quotient.mk _) (unique (rep (i n)))
      right_inv := fun q => Quotient.inductionOn q rep
      continuous_toFun := hi.quotient_map' _
      continuous_invFun := hr.quotient_map' _ }
  refine ⟨e, hsame, ?_⟩
  intro _ _ _ _ X _ μ ν ν₀ u u₀ h hu hu₀
  have he : e ∘ (fun t => (Quotient.mk _ (u t) : R.maximalDomain)) =
      fun t => Quotient.mk _ (u₀ t) := funext fun t => hsame _ _ (h t)
  refine ⟨e.continuous.measurable, ?_⟩
  rw [← hu.map_eq, Measure.map_map e.continuous.measurable hu.measurable, he, hu₀.map_eq]

end Langlands.Endoscopy.CoTempered.MainDiagram
