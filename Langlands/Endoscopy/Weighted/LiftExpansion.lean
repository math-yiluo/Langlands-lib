import Langlands.Endoscopy.Weighted.LiftSplitting
import Langlands.Endoscopy.Weighted.StableTower

/-! # Factoring the elliptic lift sum on a complementary Levi pair -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.EndoscopicLifts

variable {T : Type*} [CommGroup T] {C A B : EndoscopicLifts T}

/-- A row with the full fixed centres as comparison groups. -/
structure Full (C : EndoscopicLifts T) : Prop where
  ambient : C.G = C.fixedG
  levi : C.M = C.fixedM
  le : ∀ q, C.fixedG ≤ C.induced q

/-- Fixed-centre and projection properties for one ordered pair of Levi subgroups. -/
structure SplitPair (C A B : EndoscopicLifts T) : Prop where
  full : C.Full
  left : A.Full
  right : B.Full
  p : C.toLiftCoset.Projects A.toLiftCoset
  r : C.toLiftCoset.Projects B.toLiftCoset
  baseA : A.M' = C.M'
  baseB : B.M' = C.M'
  product : A.fixedG ⊔ B.fixedG = C.fixedM
  complementary : C.fixedG.relIndex (A.fixedG ⊓ B.fixedG) ≠ 0
  restrictA : ∀ q, C.induced q ≤ A.induced (p.project q)
  restrictB : ∀ q, C.induced q ≤ B.induced (r.project q)
  inducedProduct : ∀ (a : A.inducedElliptic) (b : B.inducedElliptic),
    A.induced a.val ⊔ B.induced b.val = C.M'

/-- Finite endoscopic expansion of values attached to elliptic lifts. -/
def expand (C : EndoscopicLifts T) [Fintype C.inducedElliptic]
    (f : C.inducedElliptic → ℂ) : ℂ := ∑ q, (C.coefficient q : ℂ) * f q

namespace SplitPair
variable (P : SplitPair C A B)

/-- The correction to the common determinant. -/
def correction (q : C.inducedElliptic) (a : A.inducedElliptic) (b : B.inducedElliptic) : ℚ :=
  (↑((C.induced q.val).relIndex (A.induced a.val ⊓ B.induced b.val)) : ℚ)⁻¹

def Matches (q : C.toLiftCoset.Lift) (a : A.inducedElliptic) (b : B.inducedElliptic) : Prop :=
  P.p.project q = a.val ∧ P.r.project q = b.val

private theorem weight (q : C.toLiftCoset.Lift) (a : A.inducedElliptic) (b : B.inducedElliptic)
    (hq : P.Matches q a b) :
    ∃ h : centerIndex C.G (C.induced q) ≠ 0,
      (C.fixedG.relIndex (A.fixedG ⊓ B.fixedG) : ℚ) *
        (C.coefficient ⟨q,h⟩ * correction ⟨q,h⟩ a b) = A.coefficient a * B.coefficient b := by
  have ha : A.fixedG.relIndex (A.induced a.val) ≠ 0 := by rw [← P.left.ambient]; exact a.property
  have hb : B.fixedG.relIndex (B.induced b.val) ≠ 0 := by rw [← P.right.ambient]; exact b.property
  have hh : C.induced q ≤ A.induced a.val ⊓ B.induced b.val := by
    rw [← hq.1, ← hq.2]; exact le_inf (P.restrictA q) (P.restrictB q)
  obtain ⟨hc, -, he⟩ := LiftCoset.fibre_weight P.p P.r a.val b.val P.product P.complementary
    (P.left.le _) (P.right.le _) ha hb (P.full.le q) hh
  refine ⟨by rw [centerIndex, P.full.ambient]; exact hc, ?_⟩
  dsimp only at he
  rw [LiftCoset.fibre_card P.p P.r P.product, P.inducedProduct a b] at he
  simp only [coefficient, leviIndex, ambientIndex, correction, centerIndex, P.full.ambient,
    P.full.levi, P.left.ambient, P.right.ambient, P.left.levi, P.right.levi, P.baseA, P.baseB,
    ← P.p.levi, ← P.r.levi, ← div_eq_mul_inv]
  exact he

variable [Fintype C.inducedElliptic]
open scoped Classical

private theorem sum_weight (a : A.inducedElliptic) (b : B.inducedElliptic) :
    (∑ q : C.inducedElliptic, if P.Matches q.val a b then C.coefficient q * correction q a b else 0) =
      A.coefficient a * B.coefficient b := by
  let U := {q : C.inducedElliptic // P.Matches q.val a b}
  let e : U ≃ LiftCoset.Fibre P.p P.r a.val b.val :=
    { toFun := fun q => ⟨q.val.val,q.property⟩
      invFun := fun t => ⟨⟨t.val, (P.weight t.val a b t.property).choose⟩,t.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let n := C.fixedG.relIndex (A.fixedG ⊓ B.fixedG)
  have hu : Fintype.card U = n := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr e, LiftCoset.fibre_card P.p P.r P.product]
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr P.complementary
  apply mul_left_cancel₀ hn
  rw [← Finset.sum_filter, Finset.sum_subtype _ (p := fun q => P.Matches q.val a b)
    (by simp) _, Finset.mul_sum]
  calc
    _ = ∑ _ : U, A.coefficient a * B.coefficient b := by
      refine Finset.sum_congr rfl fun q _ => ?_
      exact (P.weight q.val.val a b q.property).choose_spec
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, hu, nsmul_eq_mul]

variable [Fintype A.inducedElliptic] [Fintype B.inducedElliptic]
  (f : A.inducedElliptic → ℂ) (g : B.inducedElliptic → ℂ)

/-- Contribution for one lift after removing the common determinant, extended by
zero if one of the two restrictions is not elliptic. -/
def term (q : C.inducedElliptic) : ℂ :=
  ∑ a, ∑ b, if P.Matches q.val a b then (correction q a b : ℂ) * f a * g b else 0

omit [Fintype C.inducedElliptic] in
theorem term_eq (q : C.inducedElliptic) (a : A.inducedElliptic) (b : B.inducedElliptic)
    (h : P.Matches q.val a b) :
    P.term f g q = (correction q a b : ℂ) * f a * g b := by
  unfold term
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _), ite_eq_left h]
    intro y _ hy
    exact ite_eq_right fun he => hy (Subtype.ext (he.2.symm.trans h.2))
  · intro x _ hx
    exact Finset.sum_eq_zero fun _ _ => ite_eq_right fun he => hx (Subtype.ext (he.1.symm.trans h.1))

omit [Fintype C.inducedElliptic] in
theorem term_zero (q : C.inducedElliptic) (h : ∀ a b, ¬ P.Matches q.val a b) :
    P.term f g q = 0 := by simp [term, h]

/-- Summing the corrected stable contributions over ambient lifts factors
as the product of the two endoscopic expansions. -/
theorem factor : C.expand (P.term f g) = A.expand f * B.expand g := by
  unfold expand term
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hw := congrArg (fun x : ℚ => (x : ℂ)) (P.sum_weight a b)
  simp only [Rat.cast_sum, apply_ite Rat.cast, Rat.cast_mul, Rat.cast_zero] at hw
  calc
    _ = (∑ q : C.inducedElliptic, if P.Matches q.val a b then
        (C.coefficient q : ℂ) * (correction q a b : ℂ) else 0) * f a * g b := by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
    _ = _ := by rw [hw]; ring

end SplitPair
end Langlands.Endoscopy.Weighted.EndoscopicLifts
