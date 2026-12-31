import Langlands.Representation.RealReductive.CorootNorm
import Langlands.Representation.RealReductive.VoganLieSubset
import Langlands.Representation.RealReductive.VoganLiePermutation

/-! # Descent by strictly negative compact roots -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.VoganLieResolution

open Langlands.Algebra.HarishChandra LieModule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {Q : Type*} [LieRing Q] [LieAlgebra ℂ Q] {H : LieSubalgebra ℂ Q}
  [FiniteDimensional ℂ Q] (hC : IsSplitCartan H) (B : WeightBasis H) {Y : H}

include hC

/-- Any choice of signs on the positive roots has half sum bounded above at `Z`
by the half sum taken in the chamber of `Z`. -/
private theorem shifted_rho_le {T : Finset (Fin B.n)}
    (ht : ∀ a ∈ T, (B.w a Y).re < 0) (Z : H) :
    ((B.rho Y + ∑ a ∈ T, B.w a) Z).re ≤ halfPositiveSum (fun a => (B.w a Z).re) := by
  let := hC.hasCentralRadical
  obtain ⟨p,hp⟩ := negates_ad_basis B.b B.w (fun x => (x : Q))
    (fun x i => (mem_weightSpace _ _).mp (B.mem i) x)
  have hn (a) : B.w (p a) = -B.w a := (hp a).symm
  let f := fun a => if a ∈ T then (B.w a Z).re else 0
  have he : ∑ a ∈ T, (B.w a Z).re = ∑ a, f a := by simp [f]
  have hneg : ∑ a, f (p a) = ∑ a, f a := Equiv.sum_comp p f
  have h : (∑ a, if 0 < (B.w a Y).re then (B.w a Z).re else 0) + ∑ a, f a + ∑ a, f (p a) ≤
      ∑ a, max (B.w a Z).re 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro a _
    have ha := ht a
    have hb := ht (p a)
    rw [hn, LinearMap.neg_apply, Complex.neg_re] at hb
    dsimp only [f]
    rw [hn, LinearMap.neg_apply, Complex.neg_re]
    have h₀ := le_max_right (B.w a Z).re 0
    have h₁ := le_max_left (B.w a Z).re 0
    split_ifs <;> first | linarith | grind
  rw [hneg] at h
  rw [LinearMap.add_apply, Complex.add_re, LinearMap.sum_apply, Complex.re_sum, he,
    WeightBasis.rho, LinearMap.smul_apply, smul_eq_mul, inv_mul_eq_div, LinearMap.sum_apply,
    Complex.div_ofNat_re, Complex.re_sum, Finset.sum_filter, halfPositiveSum]
  linarith

open private rho_real from Langlands.Representation.RealReductive.VoganLieDominant

/-- Maximize the Weyl translates of the fixed half sum at an arbitrary Cartan element. -/
private theorem exists_rho_max (hr : IsRealRegular H Y) (Z : H) :
    ∃ w : rootReflectionGroup H,
      halfPositiveSum (fun a => (B.w a Z).re) = (w.val (B.rho Y) Z).re := by
  let := hC.finite_rootReflectionGroup
  obtain ⟨w,_,hm⟩ := Set.exists_max_image Set.univ
    (fun w : rootReflectionGroup H => (w.val (B.rho Y) Z).re) Set.finite_univ Set.univ_nonempty
  have hpos (a) (ha : 0 < (B.w a Y).re) : 0 ≤ (w.val (B.w a) Z).re := by
    obtain ⟨i,hi⟩ := exists_reflectionRoot B hC a (B.ne_zero_of_re_ne_zero ha.ne')
    rw [← hi] at ha ⊢
    have hd := rho_dominant B hC Y i ha
    have h := hm (w * i.reflection) (Set.mem_univ _)
    change (w.val (i.reflection.val (B.rho Y)) Z).re ≤ (w.val (B.rho Y) Z).re at h
    rw [i.reflection_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, Complex.sub_re, Complex.mul_re, rho_real B hC, zero_mul, sub_zero] at h
    exact nonneg_of_mul_nonneg_right (by linarith :
      0 ≤ (B.rho Y i.coroot).re * (w.val i.root Z).re) hd
  refine ⟨w,?_⟩
  obtain ⟨p,hp⟩ := compact_perm B hC w
  simp only [halfPositiveSum, WeightBasis.rho, map_smul, map_sum, LinearMap.smul_apply,
    smul_eq_mul, inv_mul_eq_div, LinearMap.sum_apply, Complex.div_ofNat_re, Complex.re_sum,
    Finset.sum_filter]
  rw [← Equiv.sum_comp p (fun a => max (B.w a Z).re 0)]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [← hp]
  split_ifs with h
  · exact max_eq_left (hpos a h)
  rw [map_zero, LinearMap.zero_apply, Complex.zero_re]
  apply max_eq_right
  by_cases ha : ⇑(B.w a) = 0
  · have hz : B.w a = 0 := LinearMap.coe_injective ha
    simp [hz]
  obtain ⟨b,hb⟩ := B.exists_neg hC a ha
  have hn := lt_of_le_of_ne (le_of_not_gt h) ((B.isRealRegular_iff Y).mp hr a ha)
  have ht := hpos b (by rw [hb, LinearMap.neg_apply, Complex.neg_re]; exact neg_pos.mpr hn)
  rwa [hb, map_neg, LinearMap.neg_apply, Complex.neg_re, neg_nonneg] at ht

/-- Switching any subset of the signs in the half sum cannot increase its norm. -/
theorem corootNormSq_shifted_rho (hr : IsRealRegular H Y) {T : Finset (Fin B.n)}
    (ht : ∀ a ∈ T, (B.w a Y).re < 0) :
    corootNormSq hC (B.rho Y + ∑ a ∈ T, B.w a) ≤ corootNormSq hC (B.rho Y) := by
  let ν := B.rho Y + ∑ a ∈ T, B.w a
  let Z := corootDirection hC ν
  obtain ⟨w,hw⟩ := exists_rho_max hC B hr Z
  have h := shifted_rho_le hC B ht Z
  rw [hw] at h
  change corootNormSq hC ν ≤ (w.val (B.rho Y) Z).re at h
  have h' := corootDirection_le hC ν (w.val (B.rho Y))
  rw [corootNormSq_weyl] at h'
  change 2 * (w.val (B.rho Y) Z).re ≤ _ at h'
  change corootNormSq hC ν ≤ _
  linarith

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Q →ₗ⁅ℂ⁆ Module.End ℂ V}
  {μ : Module.Dual ℂ H} {v : V}

/-- The direction dual to a highest weight belongs to the closed chamber. -/
theorem IsHighest.coroot_chamber (hv : IsHighest π Y μ v) (hl : LocallyFinite π)
    (hr : IsRealRegular H Y) : GradingChamber B Y (corootDirection hC μ) := by
  have hpos (a) (ha : 0 < (B.w a Y).re) : 0 ≤ (B.w a (corootDirection hC μ)).re := by
    obtain ⟨i,hi⟩ := exists_reflectionRoot B hC a (B.ne_zero_of_re_ne_zero ha.ne')
    rw [← hi] at ha ⊢
    obtain ⟨n,hn⟩ := hv.coroot_nat hl i ha
    rw [root_corootDirection_re, hn, Complex.natCast_re]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (corootNormSq_root_pos hC i).le) (by norm_num)
  refine ⟨hr,fun a ha => ?_,fun a ha => ?_⟩
  · exact lt_of_le_of_ne (le_of_not_gt fun h => ha.not_ge (hpos a h))
      ((B.isRealRegular_iff Y).mp hr a (B.ne_zero_of_re_ne_zero ha.ne))
  · by_contra! hx
    have hn := B.ne_zero_of_re_ne_zero hx.ne'
    have hy := lt_of_le_of_ne ha ((B.isRealRegular_iff Y).mp hr a hn)
    obtain ⟨b,hb⟩ := B.exists_neg hC a hn
    have ht := hpos b (by rw [hb,LinearMap.neg_apply,Complex.neg_re]; exact neg_pos.mpr hy)
    rw [hb,LinearMap.neg_apply,Complex.neg_re,neg_nonneg] at ht
    exact hx.not_ge ht

/-- A nonempty subset of strictly negative roots lowers the shifted norm. -/
theorem corootNormSq_descent (C : GradingChamber B Y (corootDirection hC μ))
    {T : Finset (Fin B.n)} (hn : T.Nonempty)
    (ht : ∀ a ∈ T, (B.w a (corootDirection hC μ)).re < 0) :
    corootNormSq hC (μ + B.rho Y + ∑ a ∈ T, B.w a) < corootNormSq hC (μ + B.rho Y) := by
  have hρ := corootNormSq_shifted_rho hC B C.regular (fun a ha => C.negative a (ht a ha))
  have hneg := Finset.sum_neg ht hn
  rw [add_assoc, corootNormSq_add, corootNormSq_add hC μ (B.rho Y),
    LinearMap.add_apply, Complex.add_re, LinearMap.sum_apply, Complex.re_sum]
  linarith

omit hC [FiniteDimensional ℂ Q] in
private theorem highest_int (hv : IsHighest π Y μ v) (hl : LocallyFinite π)
    (hr : IsRealRegular H Y) (i : ReflectionRoot H) : ∃ z : ℤ, (μ i.coroot).re = z := by
  have hn : ⇑i.root ≠ 0 := fun h => i.root_ne_zero (LinearMap.coe_injective h)
  rcases lt_or_gt_of_ne (hr _ hn i.weightSpace_ne_bot) with h | h
  · have hb : ∃ e f : Q, e ∈ LieModule.weightSpace Q ⇑(-i.root) ∧ f ∈ LieModule.weightSpace Q (-⇑(-i.root)) ∧
        ⁅e,f⁆ = ((-i.coroot : H) : Q) := by
      obtain ⟨e,f,he,hf,hef⟩ := i.bracket
      refine ⟨f,e,hf,?_,?_⟩
      · change e ∈ LieModule.weightSpace Q (- -⇑i.root)
        rwa [neg_neg]
      · rw [← lie_skew, hef]; rfl
    let j : ReflectionRoot H := ⟨-i.root,-i.coroot,by simp [i.two],hb⟩
    obtain ⟨n,hn⟩ := hv.coroot_nat hl j (neg_pos.mpr h)
    change μ (-i.coroot) = n at hn
    rw [map_neg, neg_eq_iff_eq_neg] at hn
    exact ⟨-(n : ℤ),by simp [hn]⟩
  · obtain ⟨n,hn⟩ := hv.coroot_nat hl i h
    exact ⟨n,by simp [hn]⟩

private theorem twice_rho_int (i : ReflectionRoot H) : ∃ z : ℤ, 2 * (B.rho Y i.coroot).re = z := by
  let S := Finset.univ.filter fun a => 0 < (B.w a Y).re
  have hi (a) (ha : a ∈ S) : ∃ z : ℤ, (B.w a i.coroot).re = z := by
    obtain ⟨j,hj⟩ := exists_reflectionRoot B hC a
      (B.ne_zero_of_re_ne_zero (Finset.mem_filter.mp ha).2.ne')
    obtain ⟨z,hz⟩ := j.exists_int i hC
    exact ⟨z, by rw [← hj, hz, Complex.intCast_re]⟩
  choose! z hz using hi
  refine ⟨∑ a ∈ S, z a,?_⟩
  rw [WeightBasis.rho,LinearMap.smul_apply,smul_eq_mul,inv_mul_eq_div,LinearMap.sum_apply,
    Complex.div_ofNat_re,Complex.re_sum,Int.cast_sum,mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact Finset.sum_congr rfl hz

/-- Four times the shifted norm of a highest weight is a natural number. -/
theorem IsHighest.four_norm_nat (hv : IsHighest π Y μ v) (hl : LocallyFinite π)
    (hr : IsRealRegular H Y) : ∃ n : ℕ, 4 * corootNormSq hC (μ + B.rho Y) = (n : ℝ) := by
  let := ReflectionRoot.finite hC
  let := Fintype.ofFinite (ReflectionRoot H)
  have hi (i : ReflectionRoot H) : ∃ n : ℕ, 4 * ((μ + B.rho Y) i.coroot).re ^ 2 = (n : ℝ) := by
    obtain ⟨z,hz⟩ := highest_int hv hl hr i
    obtain ⟨t,ht⟩ := twice_rho_int hC B (Y := Y) i
    refine ⟨(2*z+t).natAbs ^ 2,?_⟩
    have hcast : ∀ z : ℤ, (z.natAbs : ℝ) ^ 2 = (z : ℝ) ^ 2 := by
      rintro (z|z) <;> simp
      ring
    rw [LinearMap.add_apply,Complex.add_re,hz,Nat.cast_pow,hcast]
    push_cast
    rw [← ht]
    ring
  choose n hn using hi
  refine ⟨∑ i, n i,?_⟩
  rw [corootNormSq_eq, Finset.mul_sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => hn i

/-- Minimality among all occurring highest weights for a fixed choice of positive roots. -/
def IsLowestShifted (H : LieSubalgebra ℂ Q) (hC : IsSplitCartan H) (B : WeightBasis H)
    (π : Q →ₗ⁅ℂ⁆ Module.End ℂ V) (Y : H) (μ : Module.Dual ℂ H) : Prop :=
  (∃ v, IsHighest π Y μ v) ∧ ∀ ν w, IsHighest π Y ν w →
    corootNormSq hC (μ + B.rho Y) ≤ corootNormSq hC (ν + B.rho Y)

theorem exists_lowestShifted [Nontrivial V] (hl : LocallyFinite π) (hr : IsRealRegular H Y) :
    ∃ μ, IsLowestShifted H hC B π Y μ := by
  classical
  let := hC.isLieAbelian
  let f := fun μ => 4 * corootNormSq hC (μ + B.rho Y)
  let P := fun n : ℕ => ∃ μ v, IsHighest π Y μ v ∧ f μ = n
  have hp : ∃ n, P n := by
    obtain ⟨μ,v,_,hv⟩ := highest_of_stable π Y hl ⊤ top_ne_bot (by simp)
    obtain ⟨n,hn⟩ := hv.four_norm_nat hC B hl hr
    exact ⟨n,μ,v,hv,hn⟩
  obtain ⟨μ,v,hv,hm⟩ := Nat.find_spec hp
  refine ⟨μ,⟨v,hv⟩,?_⟩
  intro ν w hw
  obtain ⟨n,hn⟩ := hw.four_norm_nat hC B hl hr
  have h : (Nat.find hp : ℝ) ≤ n := Nat.cast_le.mpr (Nat.find_min' hp ⟨ν,w,hw,hn⟩)
  dsimp [f] at hm
  linarith

/-- No nonempty shift in the negative roots can give another occurring shifted
highest weight up to a Weyl transformation. -/
theorem IsLowestShifted.no_shift (hm : IsLowestShifted H hC B π Y μ)
    (hl : LocallyFinite π) (hr : IsRealRegular H Y) {T : Finset (Fin B.n)} (hn : T.Nonempty)
    (ht : ∀ a ∈ T, (B.w a (corootDirection hC μ)).re < 0) {ν : Module.Dual ℂ H} {u : V}
    (hu : IsHighest π Y ν u) (w : rootReflectionGroup H)
    (hw : w.val (ν + B.rho Y) = μ + B.rho Y + ∑ a ∈ T, B.w a) : False := by
  obtain ⟨v,hv⟩ := hm.1
  have h := corootNormSq_descent hC B (hv.coroot_chamber hC B hl hr) hn ht
  rw [← hw, corootNormSq_weyl] at h
  exact h.not_ge (hm.2 ν u hu)

end Langlands.RealReductive.VoganLieResolution
