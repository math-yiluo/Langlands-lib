import Langlands.Endoscopy.ECR.SpecialDerivative
import Langlands.Endoscopy.ECR.SupportDeletion
import Langlands.Endoscopy.ECR.SegmentPolynomialEnds
import Langlands.Representation.Classification.SegmentSpecialParameterUniquenessProof

/-! # The support expansion on special quotients and the base derivation -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open Aubert Aubert.SupportGrading EndpointProduct MvPolynomial
open PadicField.TopologicalData
universe v w

variable {p : ℕ} [Fact p.Prime] (E : PadicField.{v} p) (T : E.TopologicalData)
    (ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter E.Carrier _ T.topology)
    (hx : BinaryProductExactnessStatement.{v,w} E T) (hl : GradedInductionRingLawsStatement E T hx)
    (Δ : T.Segment.{max v w,v})

local notation "S" => segmentSpecialPolynomialEvaluation E T hx hl
local notation "Λ" => expansion E T hx hl (gradedDerivativeRingHom E T ψ hx hl)
local notation "χ" => supportTwist E T hx hl
local notation "δ" => supportDeletion E T ψ hx hl

/-- The support removed by a cut of length `q`, in the free abelian group. -/
def initialDegree (q : ℕ) : T.CuspidalDatum.{max v w,v} →₀ ℤ :=
  supportDegree T ((Multiset.range q).map Δ.member)

theorem initialDegree_one : initialDegree E T Δ 1 = Finsupp.single Δ.base 1 := by
  simp [initialDegree,Multiset.range_succ,Δ.member_zero]

theorem initialDegree_singleton (q : ℕ) (ρ : T.CuspidalDatum.{max v w,v}) :
    initialDegree E T Δ q = Finsupp.single ρ 1 ↔ q = 1 ∧ Δ.base = ρ := by
  constructor
  · intro h
    let tot : (T.CuspidalDatum.{max v w,v} →₀ ℤ) →+ ℤ :=
      Finsupp.liftAddHom (fun _ => AddMonoidHom.id ℤ)
    have hs (x : T.CuspidalDatum.{max v w,v}) : tot (Finsupp.single x 1) = 1 :=
      Finsupp.liftAddHom_apply_single _ _ _
    have he (k : ℕ) : tot (initialDegree E T Δ k) = k := by
      induction k with
      | zero => simp [initialDegree]
      | succ k ih =>
        rw [initialDegree,Multiset.range_succ,Multiset.map_cons,← Multiset.singleton_add,
          supportDegree_add,supportDegree_singleton,map_add,hs,← initialDegree,ih]
        simp [add_comm]
    have hq : q = 1 := by
      have aux := he q
      rw [h,hs] at aux
      omega
    rw [hq, initialDegree_one] at h
    exact ⟨hq,Finsupp.single_left_injective (one_ne_zero : (1 : ℤ) ≠ 0) h⟩
  · rintro ⟨rfl,rfl⟩
    exact initialDegree_one E T Δ

theorem supportDegree_cut (q : ℕ) (h : q < Δ.length) :
    supportDegree T Δ.cuspidalContent = initialDegree E T Δ q +
      supportDegree T (Δ.terminal q h).cuspidalContent := by
  rw [cuspidalContent_eq_map_range,cuspidalContent_eq_map_range,Segment.terminal_length]
  have hr : Multiset.range Δ.length = Multiset.range q +
      (Multiset.range (Δ.length - q)).map (q + ·) := by
    rw [← Multiset.range_add,Nat.add_sub_of_le h.le]
  rw [hr,Multiset.map_add,Multiset.map_map,supportDegree_add,initialDegree]
  simp only [Function.comp_def, Segment.terminal_member]

theorem supportTwist_special (s : ℤ) : letI := T.topology
    letI := gradedInductionRing E T hx hl
    χ s (gradedSegmentSpecial E T Δ) = AddMonoidAlgebra.single
      (s • supportDegree T Δ.cuspidalContent) (gradedSegmentSpecial E T Δ) := by
  let := T.topology
  let := gradedInductionRing E T hx hl
  have h := segmentSpecialObject_spec E T Δ
  have ht := supercuspidalSupport_eq h.isIrreducible
    (Classification.segmentQuotientCuspidalSupport E T Δ _ h.isSegmentQuotient)
  rw [supportTwist_apply, gradedSegmentSpecial,supportTwistAddHom_inclusion,segmentSpecialClass,
    rankSupportTwist_irreducible E T hx hl s _ h.isIrreducible,ht]

theorem untwist_specialTail (q : ℕ) (h : q ≤ Δ.length) : letI := T.topology
    letI := gradedInductionRing E T hx hl
    χ (-1) (specialTailClass E T Δ q) * AddMonoidAlgebra.single (supportDegree T Δ.cuspidalContent) 1 =
      AddMonoidAlgebra.single (initialDegree E T Δ q) (specialTailClass E T Δ q) := by
  let := T.topology
  let := gradedInductionRing E T hx hl
  rcases lt_or_eq_of_le h with ht | rfl
  · rw [specialTailClass,dite_eq_left ht,supportTwist_special,neg_smul,one_smul,
      AddMonoidAlgebra.single_mul_single,mul_one,supportDegree_cut E T Δ q ht,add_comm (initialDegree _ _ _ _),
      neg_add_cancel_left]
  · rw [specialTailClass,dite_eq_right (lt_irrefl _),ite_eq_left rfl,
      show gradedUnit E T = (1 : GradedGrothendieckGroup.{v,w} E T) from rfl,
      map_one,one_mul,initialDegree,cuspidalContent_eq_map_range]

theorem expansion_special : letI := T.topology
    letI := gradedInductionRing E T hx hl
    Λ (gradedSegmentSpecial E T Δ) = ∑ q ∈ Finset.range (Δ.length + 1),
      AddMonoidAlgebra.single (initialDegree E T Δ q) (specialTailClass E T Δ q) := by
  let := T.topology
  let := gradedInductionRing E T hx hl
  simp only [expansion,untwist,RingHom.comp_apply]
  rw [supportTwist_special,one_smul,AddMonoidAlgebra.mapRingHom_single,
    AddMonoidAlgebra.liftNCRingHom_single, AddMonoidAlgebra.of_apply,toAdd_ofAdd,
    gradedDerivativeRingHom_apply,gradedDerivative_special,map_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun q hq =>
    untwist_specialTail E T hx hl Δ q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))

theorem supportDeletion_special_X (ρ : T.CuspidalDatum.{max v w,v}) : letI := T.topology
    δ ρ (S (X Δ)) = S (baseDerivation ρ (X Δ)) := by
  classical
  let := T.topology
  let := gradedInductionRing E T hx hl
  have hX : ∀ Γ : T.Segment.{max v w,v}, S (X Γ) = gradedSegmentSpecial E T Γ :=
    fun Γ => MvPolynomial.eval₂Hom_X' _ _ _
  rw [hX]
  change (Λ (gradedSegmentSpecial E T Δ)).coeff (Finsupp.single ρ 1) = _
  rw [expansion_special,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,
    Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (Nat.succ_lt_succ Δ.length_pos))]
  · rw [AddMonoidAlgebra.coeff_single,initialDegree_one]
    by_cases h : Δ.base = ρ
    · subst ρ
      rw [Finsupp.single_eq_same,baseDerivation_X,baseTail,specialTailClass]
      split
      · rw [hX]; rfl
      · rw [ite_eq_left (by have := Δ.length_pos; omega),map_one]; rfl
    · rw [Finsupp.single_eq_of_ne,baseDerivation_X_of_ne h,map_zero]
      exact (Finsupp.single_left_injective (one_ne_zero : (1 : ℤ) ≠ 0)).ne (Ne.symm h)
  · intro q _ hn
    rw [AddMonoidAlgebra.coeff_single,Finsupp.single_eq_of_ne]
    exact fun he => hn ((initialDegree_singleton E T Δ q ρ).mp he.symm).1

/-- The actual single-loss coefficient in special coordinates removes the base. -/
theorem supportDeletion_special (ρ : T.CuspidalDatum.{max v w,v})
    (x : MvPolynomial T.Segment.{max v w,v} ℤ) : letI := T.topology
    δ ρ (S x) = S (baseDerivation ρ x) := by
  let := T.topology
  let := gradedInductionRing E T hx hl
  induction x using MvPolynomial.induction_on with
  | C a =>
    have hz : δ ρ 1 = 0 := by
      have hu := supportDeletion_mul E T ψ hx hl ρ 1 1
      rw [mul_one,one_mul] at hu
      exact add_left_cancel (hu.symm.trans (add_zero _).symm)
    rw [eq_intCast (C : ℤ →+* MvPolynomial T.Segment.{max v w,v} ℤ) a,map_intCast,
      ← mul_one (a : GradedGrothendieckGroup.{v,w} E T),← zsmul_eq_mul,map_zsmul,hz,smul_zero,
      Derivation.map_intCast,map_zero]
  | add x y h k => rw [map_add,map_add,map_add,map_add,h,k]
  | mul_X x Γ h =>
    rw [map_mul,supportDeletion_mul,supportDeletion_special_X,h,Derivation.leibniz,
      smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul]

end Langlands.Endoscopy.ECR.SymmetricBlocks
