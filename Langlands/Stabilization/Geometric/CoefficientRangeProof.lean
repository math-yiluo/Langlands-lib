import Langlands.Stabilization.Geometric.CoefficientRange

/-! # Propagation of equality down the two coefficient recursions -/

open Langlands.Global
open scoped Classical

universe u v w r
namespace Langlands.Stabilization.Geometric
open GeometricRange

private theorem rank_lt_of_smaller {F : Type u} [Field F] [NumberField F]
    {H G : GlobalKGroup F} (h : H.Smaller G) : H.inductionRank < G.inductionRank := by
  unfold GlobalKGroup.inductionRank
  rcases h H.nonempty.some G.nonempty.some with hdim | ⟨hdim, hH, hG⟩
  · split_ifs <;> omega
  · simp [hH, hG, hdim]

/-- Equality of the invariant inputs propagates at every selected part, and
one can compare there using the orbital range on the original index sets. -/
theorem coefficientRange : CoefficientRangeStatement.{u,v,w,r} := by
  intro F _ _ V P hinv haux
  have agree (n : ℕ) {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
      {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
      (C : CoefficientFamilies.{u,v,w,r} D) (hn : G.inductionRank = n)
      (p : ζ.Part V) (hp : P C p) :
      C.properSum orbital p = C.properSum elliptic p ∧
      C.residualCoordinates orbital p = C.residualCoordinates elliptic p ∧
      C.endoscopicCoordinates orbital p = C.endoscopicCoordinates elliptic p := by
    induction n using Nat.strong_induction_on generalizing G with
    | h n ih =>
      have hf : C.lowerFibre orbital p = C.lowerFibre elliptic p := by
        ext x
        change C.lower orbital x.val.1 = C.lower elliptic x.val.1
        by_cases h : C.lower orbital x.val.1 ≠ 0 ∨ C.lower elliptic x.val.1 ≠ 0
        · obtain ⟨L, hL, hcoeff⟩ := haux C p hp x h
          have hlt := rank_lt_of_smaller (C.proper.aux x.val.1.1).smaller
          rw [hn] at hlt
          have hb := (ih _ hlt L rfl _ hL).2.1
          rw [hcoeff orbital, hcoeff elliptic]
          unfold CoefficientFamilies.stable
          rw [hb]
        · simp only [not_or, not_not] at h
          exact h.1.trans h.2.symm
      have hs : C.properSum orbital p = C.properSum elliptic p := by
        unfold CoefficientFamilies.properSum
        rw [hf]
      have hr : C.residualCoordinates orbital p = C.residualCoordinates elliptic p := by
        unfold CoefficientFamilies.residualCoordinates
        rw [hs, hinv C p hp]
      refine ⟨hs, hr, ?_⟩
      unfold CoefficientFamilies.endoscopicCoordinates
      rw [hs, hr]
  intro G Z ζ T D C
  have h := agree _ C rfl
  refine ⟨h, ?_⟩
  intro k hk
  have hi (p) : C.invariant (k p) p = C.invariant elliptic p := by
    cases he : k p with
    | orbital => exact hinv C p (hk p he)
    | elliptic => rfl
  have he (p) : C.endoscopicCoordinates (k p) p = C.endoscopicCoordinates elliptic p := by
    cases heq : k p with
    | orbital => exact (h p (hk p heq)).2.2
    | elliptic => rfl
  have hr (p) : C.residualCoordinates (k p) p = C.residualCoordinates elliptic p := by
    cases heq : k p with
    | orbital => exact (h p (hk p heq)).2.1
    | elliptic => rfl
  simp only [hi, he, hr]
  rfl

end Langlands.Stabilization.Geometric
