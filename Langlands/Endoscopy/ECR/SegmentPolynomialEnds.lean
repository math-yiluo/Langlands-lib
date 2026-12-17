import Langlands.Endoscopy.ECR.EndpointProduct
import Langlands.Representation.Aubert.SegmentEndDerivation
import Langlands.Representation.Classification.SegmentTensorStabilizerProof

/-! # Both ends of a segment in the polynomial ring -/

noncomputable section
namespace Langlands.Endoscopy.ECR.EndpointProduct
open PadicField.TopologicalData Aubert.SegmentEndDerivation MvPolynomial
universe v w
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p} {T : E.TopologicalData}


/-- Delete the first member of a segment of length at least two. -/
def dropBase (Δ : T.Segment.{w,v}) (h : 1 < Δ.length) : T.Segment.{w,v} :=
  ⟨Δ.member 1,Δ.length - 1,by omega⟩

theorem dropBase_last (Δ : T.Segment.{w,v}) (h : 1 < Δ.length) : (dropBase Δ h).last = Δ.last := by
  change (Δ.member 1).twist ((Δ.length - 1 - 1 : ℕ) : ℝ) = Δ.base.twist ((Δ.length - 1 : ℕ) : ℝ)
  rw [Segment.member,CuspidalDatum.twist_twist,← Nat.cast_add,Nat.sub_add_cancel (by omega)]

/-- The empty segment contributes the multiplicative unit. -/
def baseTail (Δ : T.Segment.{w,v}) : (MvPolynomial T.Segment.{w,v} ℤ) :=
  if h : 1 < Δ.length then X (dropBase Δ h) else 1

open Classical in
/-- Derivation selecting the base of the segment. -/
def baseDerivation (ρ : T.CuspidalDatum.{w,v}) : Derivation ℤ (MvPolynomial T.Segment.{w,v} ℤ) (MvPolynomial T.Segment.{w,v} ℤ) :=
  mkDerivation ℤ fun Δ => if Δ.base = ρ then baseTail Δ else 0

theorem baseDerivation_X_of_ne {ρ : T.CuspidalDatum.{w,v}} {Δ : T.Segment.{w,v}} (h : Δ.base ≠ ρ) :
    baseDerivation ρ (X Δ) = 0 := by
  rw [baseDerivation,mkDerivation_X,ite_eq_right h]

theorem baseDerivation_X (Δ : T.Segment.{w,v}) : baseDerivation Δ.base (X Δ) = baseTail Δ := by
  rw [baseDerivation,mkDerivation_X,ite_eq_left rfl]

theorem baseTail_zero (Δ : T.Segment.{w,v}) : baseDerivation Δ.base (baseTail Δ) = 0 := by
  by_cases h : 1 < Δ.length
  · rw [baseTail,dite_eq_left h]
    apply baseDerivation_X_of_ne
    change Δ.member 1 ≠ Δ.base
    rw [← Δ.member_zero]
    exact (Classification.segment_member_injective E T Δ).ne one_ne_zero
  · rw [baseTail,dite_eq_right h,Derivation.map_one_eq_zero]

theorem endTail_zero (Δ : T.Segment.{w,v}) : endDerivation Δ.last (endTail Δ) = 0 := by
  by_cases h : 1 < Δ.length
  · rw [endTail_of_one_lt h]
    apply endDerivation_X_of_ne
    change Δ.member (Δ.length-1-1) ≠ Δ.member (Δ.length-1)
    exact (Classification.segment_member_injective E T Δ).ne (by omega)
  · rw [endTail_of_length_eq_one (by have := Δ.length_pos; omega),Derivation.map_one_eq_zero]

/-- Removing the opposite ends in either order gives the same polynomial,
including the unit when the segment has length two. -/
theorem tails_eq (Δ : T.Segment.{w,v}) (h : 1 < Δ.length) :
    endTail (dropBase Δ h) = baseTail (Δ.dropLastNonempty h) := by
  rfl

/-- The left outer block sees the last member. The right sees the base. -/
def factor (Δ : T.Segment.{w,v}) (h : 1 < Δ.length) : Bool → Bool → (MvPolynomial T.Segment.{w,v} ℤ)
  | true, true => X Δ
  | false, true => endTail Δ
  | true, false => baseTail Δ
  | false, false => baseTail (Δ.dropLastNonempty h)

theorem factor_ends (Δ : T.Segment.{w,v}) (h : 1 < Δ.length) :
    Ends (endDerivation Δ.last) (baseDerivation Δ.base) (factor Δ h) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro (_|_)
    · rw [factor,factor,baseTail,dite_eq_left h]
      exact (endDerivation_X_of_eq (dropBase_last Δ h)).trans (tails_eq Δ h)
    · exact endDerivation_X_of_eq rfl
  · rintro (_|_)
    · rw [factor,← tails_eq,← dropBase_last Δ h]
      exact endTail_zero _
    · exact endTail_zero Δ
  · rintro (_|_)
    · rw [factor,factor,endTail_of_one_lt h]
      exact baseDerivation_X _
    · exact baseDerivation_X Δ
  · rintro (_|_)
    · exact baseTail_zero (Δ.dropLastNonempty h)
    · exact baseTail_zero Δ

/-- A residual product whose segments miss both tests contributes no derivatives. -/
theorem residual {ι : Type*} (s : Finset ι) (Γ : ι → T.Segment.{w,v}) (Δ : T.Segment.{w,v})
    (h : ∀ i ∈ s, (Γ i).last ≠ Δ.last ∧ (Γ i).base ≠ Δ.base) :
    endDerivation Δ.last (∏ i ∈ s, X (Γ i)) = 0 ∧
    baseDerivation Δ.base (∏ i ∈ s, X (Γ i)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨a,b⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨l,r⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hi,Derivation.leibniz,Derivation.leibniz,l,r,
      endDerivation_X_of_ne a,baseDerivation_X_of_ne b]
    simp

end Langlands.Endoscopy.ECR.EndpointProduct
