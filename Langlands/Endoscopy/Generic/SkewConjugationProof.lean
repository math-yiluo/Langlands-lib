import Langlands.Endoscopy.Generic.SkewConjugation
import Langlands.Endoscopy.Generic.SkewTripleProof
import Mathlib.Algebra.Algebra.Tower
import Mathlib.RingTheory.Nilpotent.Exp

/-! # Square conjugators from a skew triple -/

noncomputable section
open LieAlgebra IsNilpotent
namespace Langlands.Endoscopy.Generic
namespace SkewConjugation
universe g
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem exp_op {A : Type*} [Ring A] [Module ℚ A] (a : A) (ha : IsNilpotent a) :
    IsNilpotent.exp (MulOpposite.op a) = MulOpposite.op (IsNilpotent.exp a) := by
  obtain ⟨n, hn⟩ := ha
  have ho : MulOpposite.op a ^ n = 0 := by rw [← MulOpposite.op_pow, hn, MulOpposite.op_zero]
  rw [IsNilpotent.exp_eq_sum ho, IsNilpotent.exp_eq_sum hn]
  change _ = MulOpposite.opAddEquiv (∑ i ∈ Finset.range n, _)
  rw [map_sum]
  simp only [MulOpposite.opAddEquiv_apply, MulOpposite.op_smul, MulOpposite.op_pow]

private theorem nilpotent_ad_exp_apply (F : Type) [Field F] [CharZero F] {A : Type*} [Ring A] [Algebra F A]
    (a : A) (ha : IsNilpotent a) :
    letI : Module ℚ A := Module.compHom A (algebraMap ℚ F)
    IsNilpotent (ad F A a) ∧ ∀ b : A,
      IsNilpotent.exp (ad F A a) b = IsNilpotent.exp a * b * IsNilpotent.exp (-a) := by
  let _ : Module ℚ A := Module.compHom A (algebraMap ℚ F)
  let l : A →ₐ[F] Module.End F A := Algebra.lmul F A
  let r : Aᵐᵒᵖ →ₐ[F] Module.End F A := Algebra.lsmul F F A
  have hD : ad F A a = l a + r (MulOpposite.op (-a)) := by
    ext b
    change a * b - b * a = a * b + b * (-a)
    rw [mul_neg, sub_eq_add_neg]
  have hcomm : Commute (l a) (r (MulOpposite.op (-a))) :=
    LinearMap.ext fun b => (mul_assoc a b (-a)).symm
  have hn : IsNilpotent (MulOpposite.op (-a)) := by
    obtain ⟨n, hz⟩ := ha.neg
    exact ⟨n, by rw [← MulOpposite.op_pow, hz, MulOpposite.op_zero]⟩
  have hnl := ha.map l
  have hnr := hn.map r
  refine ⟨?_, fun b => ?_⟩
  · rw [hD]
    exact hcomm.isNilpotent_add hnl hnr
  · rw [hD, IsNilpotent.exp_add_of_commute hcomm hnl hnr, ← IsNilpotent.map_exp ha l,
      ← IsNilpotent.map_exp hn r, exp_op _ ha.neg]
    exact (mul_assoc _ _ _).symm

variable {F : Type} [Field F] [CharZero F] {A : Type} [Ring A] [Algebra F A]

private theorem truncation (e f h : A) (he : IsNilpotent e)
    (hef : e * f - f * e = h) (hhe : h * e - e * h = (2 : F) • e) (t : F) :
    letI : Module ℚ A := Module.compHom A (algebraMap ℚ F)
    exp (t • e) * f * exp (-(t • e)) = f + t • h - t ^ 2 • e := by
  let _ : Module ℚ A := Module.compHom A (algebraMap ℚ F)
  let D := ad F A (t • e)
  obtain ⟨hn, ha⟩ := nilpotent_ad_exp_apply F _ (he.smul t)
  have h1 : D f = t • h := by
    change (t • e) * f - f * (t • e) = _
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hef]
  have h2 : D (t • h) = -(2 * t ^ 2 : F) • e := by
    change (t • e) * (t • h) - (t • h) * (t • e) = _
    simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    rw [← neg_sub (h * e), hhe, smul_neg, smul_neg, smul_smul, smul_smul, neg_smul]
    congr 2
    ring
  have h3 : D e = 0 := by
    change (t • e) * e - e * (t • e) = 0
    rw [smul_mul_assoc, mul_smul_comm, sub_self]
  have hz : D ^ 3 • f = 0 := by
    change D (D (D f)) = 0
    rw [h1, h2, map_smul, h3, smul_zero]
  rw [← ha f]
  change exp D • f = _
  rw [exp_smul_eq_sum hz hn]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_smul,
    pow_one, Nat.factorial, Nat.cast_one, inv_one, Nat.cast_mul, mul_one]
  change f + D f + ((2 : ℚ)⁻¹ • D (D f)) = _
  rw [h1, h2]
  change f + t • h + (algebraMap ℚ F (2 : ℚ)⁻¹) • _ = _
  rw [map_inv₀, map_ofNat, smul_smul, mul_neg, inv_mul_cancel_left₀ (by norm_num : (2 : F) ≠ 0),
    neg_smul, sub_eq_add_neg]

private theorem isometry (b : A) (σ : A →ₗ[F] A) (h1 : σ 1 = 1)
    (hm : ∀ a c, σ (a * c) = σ c * σ a) (a : A) (ha : IsNilpotent a)
    (hs : σ a * b + b * a = 0) :
    letI : Module ℚ A := Module.compHom A (algebraMap ℚ F)
    σ (exp a) * b * exp a = b := by
  let _ : Module ℚ A := Module.compHom A (algebraMap ℚ F)
  have hp (k : ℕ) : σ (a ^ k) * b = b * (-a) ^ k := by
    induction k with
    | zero => simp [h1]
    | succ k ih =>
      rw [pow_succ' a, hm, mul_assoc, eq_neg_of_add_eq_zero_left hs, mul_neg,
        ← mul_assoc, ih, mul_assoc, _root_.pow_succ, mul_neg, mul_neg]
  have he : σ (exp a) * b = b * exp (-a) := by
    obtain ⟨n, hn⟩ := ha
    rw [exp_eq_sum hn, exp_eq_sum (show (-a) ^ n = 0 by rw [neg_pow, hn, mul_zero]),
      map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change σ (algebraMap ℚ F _ • a ^ k) * b = b * (algebraMap ℚ F _ • (-a) ^ k)
    rw [map_smul, smul_mul_assoc, hp, mul_smul_comm]
  rw [he, mul_assoc, exp_neg_mul_exp_self ha, mul_one]

variable {G : Type g} [Group G]

private theorem shear (b : A) (σ : A →ₗ[F] A) (ρ : G →* A) (h1 : σ 1 = 1)
    (hm : ∀ a c, σ (a * c) = σ c * σ a)
    (hu : ∀ u, IsNilpotent (u - 1) → σ u * b * u = b → u ∈ Set.range ρ)
    (e f h : A) (he : IsNilpotent e) (hs : σ e * b + b * e = 0)
    (hef : e * f - f * e = h) (hhe : h * e - e * h = (2 : F) • e) (t : F) :
    ∃ g, ρ g * f = (f + t • h - t ^ 2 • e) * ρ g := by
  let _ : Module ℚ A := Module.compHom A (algebraMap ℚ F)
  have ht : σ (t • e) * b + b * (t • e) = 0 := by
    rw [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hs, smul_zero]
  obtain ⟨g,hg⟩ := hu _ (isNilpotent_exp_sub_one (he.smul t))
    (isometry b σ h1 hm _ (he.smul t) ht)
  refine ⟨g, ?_⟩
  rw [hg, ← truncation e f h he hef hhe t, mul_assoc (_ * f),
    exp_neg_mul_exp_self (he.smul t), mul_one]

private theorem cancel_left (ρ : G →* A) (u : G) {a b : A} (h : ρ u * a = ρ u * b) :
    a = b := by
  simpa only [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    using congrArg (ρ u⁻¹ * ·) h

private theorem flip (b : A) (σ : A →ₗ[F] A) (ρ : G →* A) (h1 : σ 1 = 1)
    (hm : ∀ a c, σ (a * c) = σ c * σ a)
    (hu : ∀ u, IsNilpotent (u - 1) → σ u * b * u = b → u ∈ Set.range ρ)
    (e f h : A) (he : IsNilpotent e) (hs : σ e * b + b * e = 0)
    (hf : IsNilpotent f) (hfs : σ f * b + b * f = 0)
    (hef : e * f - f * e = h) (hhe : h * e - e * h = (2 : F) • e)
    (hhf : h * f - f * h = -((2 : F) • f)) (t : Fˣ) :
    ∃ g, ρ g * f = -((t : F) ^ 2 • e) * ρ g := by
  obtain ⟨u,hu'⟩ := shear b σ ρ h1 hm hu e f h he hs hef hhe t
  obtain ⟨v,hv⟩ := shear b σ ρ h1 hm hu f e (-h) hf hfs
    (by rw [← hef, neg_sub])
    (by rw [neg_mul, mul_neg, ← neg_sub', hhf, neg_neg]) (t : F)⁻¹
  have hv' : ρ v * (-((t : F) ^ 2 • e)) = (f + (t : F) • h - (t : F) ^ 2 • e) * ρ v := by
    rw [mul_neg, mul_smul_comm, hv, ← smul_mul_assoc, ← neg_mul]
    congr 1
    rw [smul_sub, smul_add, smul_neg, smul_neg, smul_smul, smul_smul,
      show (t : F) ^ 2 * (t : F)⁻¹ = (t : F) by field_simp,
      ← mul_pow, mul_inv_cancel₀ t.ne_zero, one_pow, one_smul]
    abel
  refine ⟨v⁻¹ * u, cancel_left ρ v ?_⟩
  rw [← mul_assoc, ← map_mul, mul_inv_cancel_left, hu', ← mul_assoc, hv', mul_assoc,
    ← map_mul, mul_inv_cancel_left]

end SkewConjugation

/-- Compare the two conjugations carrying the lowering operator
to the negative of a square multiple of the raising operator. -/
theorem skewConjugation : SkewConjugationStatement := by
  intro F _ _ A _ _ _ G _ b σ tr ρ hb h1 hm hσ hs hc ht hn hu e he hes t
  obtain ⟨h,f,_,hfs,hf,hef,hhe,hhf⟩ := skewTriple b σ tr hb hm hσ hs hc ht hn e he hes
  have hflip := SkewConjugation.flip b σ ρ h1 hm hu e f h he hes hf hfs hef hhe hhf
  obtain ⟨u,hu'⟩ := hflip t
  obtain ⟨v,hv⟩ := hflip 1
  rw [Units.val_one, one_pow, one_smul, neg_mul] at hv
  rw [neg_mul] at hu'
  have hinv : ρ v⁻¹ * e = -(f * ρ v⁻¹) := by
    apply SkewConjugation.cancel_left ρ v
    rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul, mul_neg,
      ← mul_assoc, hv, neg_mul, neg_neg, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  refine ⟨u * v⁻¹, ?_⟩
  rw [map_mul, mul_assoc, hinv, mul_neg, ← mul_assoc, hu', neg_mul, neg_neg, mul_assoc]

end Langlands.Endoscopy.Generic
