import Langlands.Endoscopy.Real.ProductRealRotationDual

/-! # The two sign representatives in a dual alternant -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum
variable {s : Shape} {m : ℕ} {z : PairSigns m} {hn : s.NO = 2 * (m + 1)} {a : Move s}

theorem toRotationDual_eq_iff {u v : PairSigns m} :
    toRotationDual m u = toRotationDual m v ↔ u = v ∨ u = -v := by
  rw [show toRotationDual m u = toRotationDual m v ↔ u / v ∈ (diagonalSigns m).range from
    QuotientGroup.eq_iff_div_mem]
  constructor
  · rintro ⟨c,hc⟩
    have he := div_eq_iff_eq_mul.mp hc.symm
    rcases Int.units_eq_one_or c with h|h
    · left
      rw [he,h,show diagonalSigns m 1 = 1 from map_one _,one_mul]
    · right
      rw [he,h]
      exact funext fun i => neg_one_mul (v i)
  · rintro (rfl|rfl)
    · exact ⟨1,by rw [map_one,div_self']⟩
    · exact ⟨-1,(div_eq_iff_eq_mul.mpr (funext fun i => (neg_one_mul (v i)).symm)).symm⟩

theorem pushSigns_eq_iff (hn : s.NO = 2 * (m + 1)) (b : Move s) (u v : PairSigns m) :
    pushSigns hn b u = v ↔ planeSigns hn b v = u := by
  constructor
  · rintro rfl
    funext i
    exact congrArg u ((planeOrder hn b).symm_apply_apply i)
  · rintro rfl
    funext i
    exact congrArg v ((planeOrder hn b).apply_symm_apply i)

theorem rotationLabel_placementSigns (hn : s.NO = 2 * (m + 1)) (b : Move s)
    (z u : PairSigns m) : rotationLabel (placementSigns hn z b) (toRotationDual m u) =
      signLabel m z (pushSigns hn b u) / signLabel m z u := by
  rw [rotationLabel_apply,map_div,MonoidHom.div_apply,← signLabel_planeSigns hn b]
  rfl

namespace Chamber
variable {k : s.I → ℕ} (C : Chamber s k)

/-- The alternating sum for a fixed assignment of both sign blocks, before taking
signs modulo the diagonal. -/
def signFibre (hn : s.NO = 2 * (m + 1)) (a : Move s) (u v : PairSigns m)
    (t : Coordinates s) : ℂ :=
  ∑ b : ParityMoves a with pushSigns hn b.val u = v,
    ((b.val.1.sign : ℤ) : ℂ) * ∏ j, (act b.val t j : ℂ) ^ C.weight j

theorem signFibre_zero (hn : s.NO = 2 * (m + 1)) (a : Move s) (u v : PairSigns m)
    (t : Coordinates s) (h : positivePlanes u ≠ positivePlanes v) :
    C.signFibre hn a u v t = 0 := by
  apply Finset.sum_eq_zero
  intro b hb
  have he := (pushSigns_eq_iff hn b.val u v).mp (Finset.mem_filter.mp hb).2
  exact (h (he ▸ (placementSigns hn v b.val).property)).elim

theorem dualAlternant_representatives (hn : s.NO = 2 * (m + 1)) (a : Move s)
    (z u v : PairSigns m) (t : Coordinates s) :
    C.dualAlternant hn a z (toRotationDual m u) (toRotationDual m v) t =
      ((signLabel m z v / signLabel m z u : ℂˣ) : ℂ) * C.signFibre hn a u v t +
      ((signLabel m z (-v) / signLabel m z u : ℂˣ) : ℂ) * C.signFibre hn a u (-v) t := by
  have hv : v ≠ -v := by
    intro he
    have hc : v none = -(v none) := congrFun he none
    rcases Int.units_eq_one_or (v none) with h|h <;> rw [h] at hc <;> norm_num at hc
  simp only [dualAlternant,signFibre,pushDual_apply,toRotationDual_eq_iff,
    Finset.sum_filter,Finset.mul_sum,← Finset.sum_add_distrib,rotationLabel_placementSigns]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : pushSigns hn b.val u = v
  · simp [h,hv,mul_assoc]
  by_cases h' : pushSigns hn b.val u = -v
  · simp [h',Ne.symm hv,mul_assoc]
  simp [h,h']

theorem markedAlternant_representatives (hn : s.NO = 2 * (m + 1)) (a : Move s)
    (u : PairSigns m) (r : RotationSigns z) (t : Coordinates s) :
    C.markedAlternant hn a (fun y => (rotationLabel y (toRotationDual m u) : ℂ)) r t =
      ∑ v : PairSigns m, ((signLabel m r.val v / signLabel m z u : ℂˣ) : ℂ) *
        C.signFibre hn a u v t := by
  simp only [markedAlternant,signFibre,Finset.sum_filter,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    rotationLabel_apply,map_div,MonoidHom.div_apply,← mul_assoc]
  rw [← signLabel_planeSigns hn b.val]
  rfl

/-- Only the specified assignment contributes for matching unequal block sizes. -/
theorem dualAlternant_unbalanced (hn : s.NO = 2 * (m + 1)) (a : Move s)
    (z u v : PairSigns m) (t : Coordinates s) (h : positivePlanes u = positivePlanes v)
    (hu : 2 * positivePlanes u ≠ m + 1) :
    C.dualAlternant hn a z (toRotationDual m u) (toRotationDual m v) t =
      ((signLabel m z v / signLabel m z u : ℂˣ) : ℂ) * C.signFibre hn a u v t := by
  have hv : positivePlanes v + positivePlanes (-v) = m + 1 := by
    simp only [positivePlanes,Fintype.card_subtype,Finset.card_filter,← Finset.sum_add_distrib,Pi.neg_apply]
    have hs (i : EvenOrthogonal.Half m) :
        (if v i = 1 then 1 else 0 : ℕ) + (if -v i = 1 then 1 else 0) = 1 := by
      rcases Int.units_eq_one_or (v i) with h'|h' <;> norm_num [h']
    simp only [hs]
    simp [EvenOrthogonal.Half]
  rw [C.dualAlternant_representatives,C.signFibre_zero hn a u (-v) t (by omega),mul_zero,add_zero]

end Chamber
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
