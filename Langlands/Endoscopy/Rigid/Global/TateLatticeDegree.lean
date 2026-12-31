import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic.Abel

/-! # Removing the degree in a simultaneous two-cocycle -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.TateLattice

universe u

variable {G X J C W : Type u} [Group G] [AddCommGroup X] [DistribMulAction G X]
  [AddCommGroup J] [DistribMulAction G J] [AddCommGroup C] [DistribMulAction G C]
  [MulAction G W]

/-- The additive version of a multiplicative coefficient action. -/
@[instance_reducible]
def additiveAction {M : Type u} [CommGroup M] [MulDistribMulAction G M] :
    DistribMulAction G (Additive M) where
  smul g a := Additive.ofMul (g • a.toMul)
  one_smul a := congrArg Additive.ofMul (one_smul G a.toMul)
  mul_smul g h a := congrArg Additive.ofMul (mul_smul g h a.toMul)
  smul_zero g := congrArg Additive.ofMul (show g • (1 : M) = 1 from smul_one g)
  smul_add g a b := congrArg Additive.ofMul (smul_mul' g a.toMul b.toMul)

/-- Precomposition by a translate. -/
def pre {A : Type*} [AddCommGroup A] (f : X →+ A) (g : G) : X →+ A :=
  f.comp (DistribMulAction.toAddMonoidEnd G X g)

@[simp] theorem pre_apply {A : Type*} [AddCommGroup A] (f : X →+ A) (g : G) (x : X) :
    pre f g x = f (g • x) := rfl

/-- Multiply a fixed coefficient by an integral linear form. -/
def times (f : X →+ ℤ) (a : J) : X →+ J where
  toFun x := f x • a
  map_zero' := by rw [map_zero, zero_smul]
  map_add' x y := by rw [map_add, add_smul]

@[simp] theorem times_apply (f : X →+ ℤ) (a : J) (x : X) : times f a x = f x • a := rfl

variable [Fintype G] [Fintype W]

open Classical in
private def weight (y : X →+ ℤ) (w₀ w : W) : X →+ ℤ :=
  ∑ g : G, if g • w₀ = w then pre y g⁻¹ else 0

private theorem weight_eval {Y : Type*} [AddCommGroup Y] (y : X →+ ℤ) (w₀ : W) (x : X) (f : W → Y) :
    ∑ w, weight (G := G) y w₀ w x • f w = ∑ g : G, y (g⁻¹ • x) • f (g • w₀) := by
  classical
  simp only [weight, AddMonoidHom.finsetSum_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single (g • w₀)]
  · simp
  · intro w _ hw
    simp [Ne.symm hw]
  · simp

omit [Fintype W] in
private theorem weight_act (y : X →+ ℤ) (w₀ w : W) (q : G) (x : X) :
    weight (G := G) y w₀ (q • w) (q • x) = weight (G := G) y w₀ w x := by
  classical
  unfold weight
  rw [AddMonoidHom.finsetSum_apply, AddMonoidHom.finsetSum_apply,
    ← Equiv.sum_comp (Equiv.mulLeft q) (fun g => (if g • w₀ = q • w then pre y g⁻¹ else 0) (q • x))]
  simp [mul_smul]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases h : g • w₀ = w <;> simp [h, mul_smul]

private def correction (y : X →+ ℤ) (w₀ : W) (c : G → G → W → J) (q : G) : X →+ J :=
  ∑ t : G, times (pre y (q*t)⁻¹) (c q t ((q*t) • w₀))

omit [Fintype W] in
private theorem correction_boundary (y : X →+ ℤ) (w₀ : W) (c : G → G → W → J)
    (hc : ∀ q r t w, q • c r t (q⁻¹ • w) + c q (r*t) w = c (q*r) t w + c q r w)
    (q r : G) (x : X) : q • correction y w₀ c r (q⁻¹ • x) - correction y w₀ c (q*r) x +
      correction y w₀ c q x = ∑ g : G, y (g⁻¹ • x) • c q r (g • w₀) := by
  simp only [correction, AddMonoidHom.finsetSum_apply, times_apply, pre_apply, Finset.smul_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft r) (fun t => y ((q*t)⁻¹ • x) • c q t ((q*t) • w₀)),
    ← Equiv.sum_comp (Equiv.mulLeft (q*r)) (fun g => y (g⁻¹ • x) • c q r (g • w₀)),
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have e := hc q r t ((q*(r*t)) • w₀)
  rw [mul_smul q, inv_smul_smul] at e
  simp only [Equiv.coe_mulLeft, mul_assoc, mul_inv_rev, mul_smul]
  rw [smul_comm q, ← smul_sub, ← smul_add]
  apply congrArg (_ • ·)
  rw [sub_add_eq_add_sub]
  exact sub_eq_iff_eq_add.mpr (by simpa only [mul_smul, add_comm (c (q*r) t _)] using e)

/-- Correct a divisor and a cochain simultaneously using a norm preimage
for the degree and a lift of a principal crossed homomorphism. -/
theorem removeDegree [Module.Free ℤ X] (p : J →+ C) (hp : Function.Surjective p)
    (hpg : ∀ (g : G) a, p (g • a) = g • p a) (w₀ : W) (c : G → G → W → J)
    (hc : ∀ q r t w, q • c r t (q⁻¹ • w) + c q (r*t) w = c (q*r) t w + c q r w)
    (k : G → G → C) (hk : ∀ q r w, p (c q r w) = k q r)
    (hs : ∀ (l : X →+ ℤ), (∀ (q : G) x, l (q⁻¹ • x) = l x) →
      ∀ b : G → X →+ C, (∀ q r x, q • b r (q⁻¹ • x) - b (q*r) x + b q x = l x • k q r) →
        ∃ (y : X →+ ℤ) (v : X →+ C), (∀ x, ∑ g : G, y (g⁻¹ • x) = l x) ∧
          ∀ g x, b g x - ∑ t : G, y ((g*t)⁻¹ • x) • k g t = g • v (g⁻¹ • x) - v x)
    (z : G → G → X →+ J) (hz : ∀ q r x, p (z q r x) = 0)
    (d : W → X →+ ℤ) (hd : ∀ (q : G) w x, d (q • w) (q • x) = d w x)
    (b : G → X →+ J) (hb : ∀ q r x, z q r x = (∑ w, d w x • c q r w) +
      (q • b r (q⁻¹ • x) - b (q*r) x + b q x)) :
    ∃ (e : W → X →+ ℤ) (a : G → X →+ J), (∀ x, ∑ w, e w x = 0) ∧
      (∀ (q : G) w x, e (q • w) (q • x) = e w x) ∧ (∀ q x, p (a q x) = 0) ∧
      ∀ q r x, z q r x = (∑ w, e w x • c q r w) + (q • a r (q⁻¹ • x) - a (q*r) x + a q x) := by
  let l := ∑ w, d w
  have hl (q : G) (x : X) : l (q⁻¹ • x) = l x := by
    unfold l
    rw [AddMonoidHom.finsetSum_apply, AddMonoidHom.finsetSum_apply,
      ← Equiv.sum_comp (MulAction.toPerm q⁻¹) (fun w => d w (q⁻¹ • x))]
    exact Finset.sum_congr rfl fun w _ => hd _ _ _
  have h (q r : G) (x : X) := congrArg p (hb q r x)
  simp only [hz, map_add, map_sum, map_zsmul, hk, map_sub, hpg, ← Finset.sum_smul] at h
  obtain ⟨y,v,hy,hv⟩ := hs l hl (fun q => -(p.comp (b q))) (by
    intro q r x
    simp only [l, AddMonoidHom.finsetSum_apply, AddMonoidHom.neg_apply,
      AddMonoidHom.comp_apply, smul_neg]
    rw [eq_neg_of_add_eq_zero_left (h q r x).symm]
    abel)
  obtain ⟨u,hu⟩ := Module.projective_lifting_property p.toIntLinearMap v.toIntLinearMap hp
  have hu' (x) : p (u x) = v x := LinearMap.congr_fun hu x
  let a (q : G) := b q + correction y w₀ c q +
    ((DistribMulAction.toAddMonoidEnd G J q).comp (pre u.toAddMonoidHom q⁻¹) - u.toAddMonoidHom)
  refine ⟨fun w => d w - weight (G := G) y w₀ w, a, ?_, ?_, ?_, ?_⟩
  · intro x
    have hw := weight_eval (G := G) y w₀ x (fun _ => (1 : ℤ))
    simp at hw
    rw [hy x] at hw
    simp only [AddMonoidHom.sub_apply, Finset.sum_sub_distrib, hw]
    exact sub_eq_zero.mpr (AddMonoidHom.finsetSum_apply _ _ _).symm
  · intro g w x
    rw [AddMonoidHom.sub_apply, AddMonoidHom.sub_apply, hd, weight_act]
  · intro q x
    have he := hv q x
    change -p (b q x) - _ = _ at he
    change p (b q x + correction y w₀ c q x + (q • u (q⁻¹ • x) - u x)) = 0
    simp only [correction, AddMonoidHom.finsetSum_apply, times_apply, pre_apply,
      map_add, map_sum, map_zsmul, hk, map_sub, hpg, hu']
    rw [← he]
    abel
  intro q r x
  have ha (g : G) (z : X) : a g z = b g z + correction y w₀ c g z + (g • u (g⁻¹ • z) - u z) := rfl
  simp only [AddMonoidHom.sub_apply, sub_smul, Finset.sum_sub_distrib, weight_eval,
    ha, smul_add, smul_sub, ← mul_smul, mul_inv_rev]
  rw [hb, ← correction_boundary y w₀ c hc]
  abel

end Langlands.Endoscopy.Rigid.Global.TateLattice
