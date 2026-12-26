import Langlands.Endoscopy.Weighted.SignedDefect
import Langlands.Endoscopy.Weighted.WeylRestriction

/-! # Changing the positive representatives of a signed enlargement -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.RootSigns
open Principal WeylCup

variable {G I K U V : Type*} [Group G] [CommGroup K] [CommGroup U] [CommGroup V]
  {C : TorusComplex G U V} {a : G →* MulAut K} (s : RootSigns G I) (b : I → Bool)

/-- Reverse the representatives indicated by `b`, keeping the index of
each unordered pair. -/
def reorient : RootSigns G I where
  perm := s.perm
  neg g i := xor (b i) (xor (s.neg g i) (b (s.back g i)))
  one i := by rw [s.one,s.back_one]; cases b i <;> rfl
  mul g h i := by
    rw [s.mul,s.back_mul]
    change xor (b i) (xor (xor (s.neg g i) (s.neg h (s.back g i))) (b (s.back h (s.back g i)))) =
      xor _ (xor (b (s.back g i)) (xor (s.neg h (s.back g i)) (b (s.back h (s.back g i)))))
    simp only [← Bool.xor_assoc]
    cases b (s.back g i) <;> simp

@[simp] theorem reorient_back (g : G) (i : I) : (s.reorient b).back g i = s.back g i := rfl

theorem reorient_neg (g : G) (i : I) : (s.reorient b).neg g i =
    xor (b i) (xor (s.neg g i) (b (s.back g i))) := rfl

variable [Fintype I]

/-- Reverse one member of each two-cycle which the involution takes to
negative representatives. -/
def forInvolution (g : G) (i : I) : Bool :=
  s.neg g i && decide (Fintype.equivFin I i < Fintype.equivFin I (s.back g i))

theorem forInvolution_neg {g : G} (hg : g * g = 1) (i : I) :
    (s.reorient (s.forInvolution g)).neg g i = true ↔ s.neg g i = true ∧ s.back g i = i := by
  have he : s.back g (s.back g i) = i := by rw [← back_mul,hg,back_one]
  have hn : s.neg g (s.back g i) = s.neg g i := by
    have h := s.mul g g i
    rw [hg,s.one] at h
    change false = xor (s.neg g i) (s.neg g (s.back g i)) at h
    cases h₁ : s.neg g i <;> cases h₂ : s.neg g (s.back g i) <;> simp_all
  rw [reorient_neg]
  by_cases hi : s.back g i = i
  · simp [forInvolution,hi]
  · have hne := (Fintype.equivFin I).injective.ne hi
    rcases lt_or_gt_of_ne hne with hl|hl <;>
      cases h : s.neg g i <;> simp [forInvolution,hn,h,he,hi,hl,not_lt_of_ge hl.le]

namespace Coordinates
variable {s} (r : s.Coordinates a C)

omit [Fintype I] in
/-- Reverse both characters of the indicated pairs. -/
def reorient : (s.reorient b).Coordinates a C where
  coroot i := if b i then (r.coroot i)⁻¹ else r.coroot i
  root i := if b i then (r.root i)⁻¹ else r.root i
  killed i t := by split <;> simp [r.killed]
  kills i u := by split <;> simp [r.kills]
  coroot_eq g i t := by
    rw [reorient_neg,reorient_back]
    cases h : b i <;> cases k : b (s.back g i) <;> cases m : s.neg g i <;>
      simp [r.coroot_eq,m]
  root_eq g i v := by
    rw [reorient_neg,reorient_back]
    cases h : b i <;> cases k : b (s.back g i) <;> cases m : s.neg g i <;>
      simp [r.root_eq,m]

/-- The coroot product over the changed directions. -/
def changeProduct : (I → K) →* U where
  toFun t := ∏ i, if b i then r.coroot i (t i) else 1
  map_one' := by simp
  map_mul' t u := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split <;> simp

/-- The root values at the changed directions, with ones elsewhere. -/
def changeValues : V →* (I → K) where
  toFun v i := if b i then r.root i v else 1
  map_one' := by funext i; simp
  map_mul' v w := by funext i; simp only [Pi.mul_apply]; split <;> simp

/-- Change of coordinates on the cochain torus. -/
def change₀ : (U × (I → K)) ≃* (U × (I → K)) where
  toFun u := (u.1 * r.changeProduct b u.2,u.2)
  invFun u := (u.1 / r.changeProduct b u.2,u.2)
  left_inv u := by simp
  right_inv u := by simp
  map_mul' u v := by simp; ac_rfl

/-- Change of coordinates on the point torus. -/
def change₁ : (V × (I → K)) ≃* (V × (I → K)) where
  toFun v := (v.1,v.2 * r.changeValues b v.1)
  invFun v := (v.1,v.2 / r.changeValues b v.1)
  left_inv v := by simp
  right_inv v := by simp
  map_mul' u v := by simp; ac_rfl

private theorem change_left (g : G) (t : I → K) :
    r.left g t * r.changeProduct b (s.act a g t) =
      C.act₀ g (r.changeProduct b t) * (r.reorient b).left g t := by
  simp only [left,inversion,MonoidHom.inv_apply,MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    changeProduct,MonoidHom.coe_mk,OneHom.coe_mk,map_prod,← Finset.prod_inv_distrib]
  rw [← Equiv.prod_comp (s.back g) (fun i => C.act₀ g (if b i then r.coroot i (t i) else 1)),
    ← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [act_apply,reorient_back,reorient_neg,apply_ite (C.act₀ g),map_one,r.coroot_eq]
  rcases Bool.eq_false_or_eq_true (b i) with h|h <;>
    rcases Bool.eq_false_or_eq_true (b (s.back g i)) with k|k <;>
    rcases Bool.eq_false_or_eq_true (s.neg g i) with m|m <;>
    simp [reorient,h,k,m]

omit [Fintype I] in
private theorem change_right (g : G) (v : V) :
    r.right g v * r.changeValues b (C.act₁ g v) =
      s.act a g (r.changeValues b v) * (r.reorient b).right g v := by
  funext i
  simp only [right,changeValues,MonoidHom.coe_mk,OneHom.coe_mk,Pi.mul_apply,act_apply,
    reorient_neg,r.root_eq]
  rcases Bool.eq_false_or_eq_true (b i) with h|h <;>
    rcases Bool.eq_false_or_eq_true (b (s.back g i)) with k|k <;>
    rcases Bool.eq_false_or_eq_true (s.neg g i) with m|m <;>
    simp [reorient,h,k,m,r.root_eq]

/-- Algebraic change of the full complexes. Regularity of cochains is
left separate from the equivariance and differential equations. -/
def change : (restrict (MonoidHom.id G) r.common.full).Map
    (restrict (MonoidHom.id G) (r.reorient b).common.full) where
  f₀ := (r.change₀ b).toMonoidHom
  f₁ := (r.change₁ b).toMonoidHom
  eq₀ g u := by
    refine Prod.ext ?_ rfl
    change C.act₀ g u.1 * r.left g u.2 * r.changeProduct b (s.act a g u.2) =
      C.act₀ g (u.1 * r.changeProduct b u.2) * (r.reorient b).left g u.2
    rw [map_mul,mul_assoc,r.change_left,mul_assoc]
  eq₁ g v := by
    refine Prod.ext rfl ?_
    change s.act a g v.2 * r.right g v.1 * r.changeValues b (C.act₁ g v.1) =
      s.act a g (v.2 * r.changeValues b v.1) * (r.reorient b).right g v.1
    rw [map_mul,mul_assoc,r.change_right,mul_assoc]
  comm u := by
    change (C.d u.1,u.2 * r.changeValues b (C.d u.1)) = (C.d (u.1 * r.changeProduct b u.2),u.2)
    have h : r.changeValues b (C.d u.1) = 1 := by funext i; simp [changeValues,r.kills]
    simp [h,changeProduct,map_prod,apply_ite C.d,r.killed]
  regular _ _ := trivial

theorem change₀_apply (u : U × (I → K)) :
    (r.change b).f₀ u = (u.1 * r.changeProduct b u.2,u.2) := rfl

theorem change₁_apply (v : V × (I → K)) :
    (r.change b).f₁ v = (v.1,v.2 * r.changeValues b v.1) := rfl

theorem change₀_bijective : Function.Bijective (r.change b).f₀ := (r.change₀ b).bijective

theorem change₁_bijective : Function.Bijective (r.change b).f₁ := (r.change₁ b).bijective

end Coordinates
end Langlands.Endoscopy.Weighted.RootSigns
