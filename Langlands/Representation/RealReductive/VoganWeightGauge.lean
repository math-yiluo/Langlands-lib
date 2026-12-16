import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Minimal
import Mathlib.Tactic.Linarith

/-! # Finite tests for inequalities linear on weight cones -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution.WeightCone
universe u i
variable {E : Type u} [AddCommGroup E] [Module ℝ E] {I : Type i}

/-- Positive homogeneity and additivity within closed cones of the arrangement
of the given weights. -/
structure OnCones (d : I → Module.Dual ℝ E) (f : E → ℝ) : Prop where
  smul : ∀ (t : ℝ), 0 ≤ t → ∀ x, f (t • x) = t * f x
  add : ∀ x y, (∀ i, 0 ≤ d i x * d i y) → f (x+y) = f x + f y

variable (d : I → Module.Dual ℝ E) [Fintype I]

/-- Sum of the positive parts of all weights. -/
def gauge (x : E) : ℝ := ∑ i, max (d i x) 0

theorem gauge_onCones : OnCones d (gauge d) where
  smul t ht x := by
    unfold gauge
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_eq_mul,mul_max_of_nonneg _ _ ht,mul_zero]
  add x y h := by
    unfold gauge
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add]
    rcases mul_nonneg_iff.mp (h i) with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · rw [max_eq_left hx,max_eq_left hy,max_eq_left (add_nonneg hx hy)]
    · rw [max_eq_right hx,max_eq_right hy,max_eq_right (add_nonpos hx hy),zero_add]

private def pattern (x : E) : Set I × Set I := ({i | 0 < d i x},{i | d i x < 0})

private def supp (x : E) : Finset I := Finset.univ.filter fun i => d i x ≠ 0

private theorem mem_supp (x : E) (i : I) : i ∈ supp d x ↔ d i x ≠ 0 := by simp [supp]

omit [Fintype I] in
private theorem sign_of_pattern {x y : E} (h : pattern d x = pattern d y) (i : I) :
    (d i x = 0 ∧ d i y = 0) ∨ (0 < d i x ∧ 0 < d i y) ∨ (d i x < 0 ∧ d i y < 0) := by
  have hp : 0 < d i x ↔ 0 < d i y := Set.ext_iff.mp (congrArg Prod.fst h) i
  have hn : d i x < 0 ↔ d i y < 0 := Set.ext_iff.mp (congrArg Prod.snd h) i
  rcases lt_trichotomy (d i x) 0 with hi | hi | hi
  · exact Or.inr (Or.inr ⟨hi,hn.mp hi⟩)
  · left
    exact ⟨hi,le_antisymm (le_of_not_gt (mt hp.mpr (not_lt_of_ge hi.le)))
      (le_of_not_gt (mt hn.mpr (not_lt_of_ge hi.ge)))⟩
  · exact Or.inr (Or.inl ⟨hi,hp.mp hi⟩)

private theorem supp_eq {x y : E} (h : pattern d x = pattern d y) : supp d x = supp d y := by
  ext i
  rw [mem_supp,mem_supp]
  rcases sign_of_pattern d h i with ⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩
  · simp [hx,hy]
  · exact iff_of_true hx.ne' hy.ne'
  · exact iff_of_true hx.ne hy.ne

private theorem cut {x y : E} (hx : gauge d x = 1) (h : pattern d x = pattern d y) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, 0 ≤ d i (x - t • y) * d i (t • y)) ∧
      (supp d (x - t • y)).card < (supp d x).card := by
  have hs : (supp d x).Nonempty := by
    by_contra hn
    have hz (i : I) : d i x = 0 := by
      by_contra hi
      exact hn ⟨i,(mem_supp d x i).mpr hi⟩
    simp [gauge,hz] at hx
  obtain ⟨k,hk,hmin⟩ := (supp d x).exists_min_image (fun i => d i x / d i y) hs
  let t := d k x / d k y
  have ht : 0 < t := by
    rcases sign_of_pattern d h k with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact ((mem_supp d x k).mp hk ha).elim
    · exact div_pos ha hb
    · exact div_pos_of_neg_of_neg ha hb
  refine ⟨t,ht,?_,Finset.card_lt_card ⟨?_,?_⟩⟩
  · intro i
    rw [map_sub,map_smul,smul_eq_mul]
    rcases sign_of_pattern d h i with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
    · simp [hb]
    · have he : t ≤ d i x / d i y := hmin i ((mem_supp d x i).mpr ha.ne')
      exact mul_nonneg (sub_nonneg.mpr ((le_div_iff₀ hb).mp he)) (mul_pos ht hb).le
    · have he : t ≤ d i x / d i y := hmin i ((mem_supp d x i).mpr ha.ne)
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ((le_div_iff_of_neg hb).mp he))
        (mul_neg_of_pos_of_neg ht hb).le
  · intro i hi
    apply (mem_supp d x i).mpr
    intro he
    have hy : d i y = 0 := by
      by_contra hy
      exact (mem_supp d x i).mp (by rw [supp_eq d h]; exact (mem_supp d y i).mpr hy) he
    exact (mem_supp d _ i).mp hi (by rw [map_sub,map_smul,he,hy,smul_zero,sub_zero])
  · intro hs'
    have hy := (mem_supp d y k).mp (supp_eq d h ▸ hk)
    apply (mem_supp d _ k).mp (hs' hk)
    rw [map_sub,map_smul,smul_eq_mul,show t * d k y = d k x from div_mul_cancel₀ _ hy,sub_self]

variable (hp : ∀ x, x ≠ 0 → 0 < gauge d x)
include hp in
private theorem smaller {f : E → ℝ} (hf : OnCones d f) {x y : E}
    (hx : gauge d x = 1) (hy : gauge d y = 1) (h : pattern d x = pattern d y)
    (hne : x ≠ y) (hfx : 0 < f x) (hle : f y ≤ f x) :
    ∃ z, 0 < f z ∧ (supp d z).card < (supp d x).card := by
  obtain ⟨t,ht,ha,hc⟩ := cut d hx h
  have hg := (gauge_onCones d).add _ _ ha
  rw [sub_add_cancel,hx,(gauge_onCones d).smul t ht.le,hy,mul_one] at hg
  have hn : x - t • y ≠ 0 := by
    intro he
    rw [he,show gauge d 0 = 0 by simp [gauge],zero_add] at hg
    exact hne (by simpa [← hg] using sub_eq_zero.mp he)
  have hlt : t < 1 := by linarith [hp _ hn]
  have he := hf.add _ _ ha
  rw [sub_add_cancel,hf.smul t ht.le] at he
  refine ⟨_,?_,hc⟩
  linarith [mul_lt_mul_of_pos_right hlt hfx,mul_le_mul_of_nonneg_left hle ht.le]

/-- Unit directions that are uniquely specified by their weight signs. -/
def rays : Set E := {x | gauge d x = 1 ∧ ∀ y, gauge d y = 1 → pattern d x = pattern d y → x = y}

theorem finite_rays : (rays d).Finite := by
  classical
  exact Set.Finite.of_injOn (f := pattern d) (Set.mapsTo_univ _ _)
    (fun _ hx _ hy h => hx.2 _ hy.1 h) Set.finite_univ

theorem gauge_of_mem_rays {x : E} (hx : x ∈ rays d) : gauge d x = 1 := hx.1

include hp in
/-- Positivity anywhere is detected on a finite set depending only on the weights. -/
theorem positive_on_ray {f : E → ℝ} (hf : OnCones d f) (hex : ∃ x, 0 < f x) :
    ∃ x ∈ rays d, 0 < f x := by
  obtain ⟨z,hz,hmin⟩ := exists_minimalFor_of_wellFoundedLT (fun z => 0 < f z)
    (fun z => (supp d z).card) hex
  have h0 : f 0 = 0 := by simpa using hf.smul 0 le_rfl 0
  have hg := hp z (by rintro rfl; exact (lt_irrefl _ (h0 ▸ hz)))
  let x := (gauge d z)⁻¹ • z
  have hx : gauge d x = 1 := by
    dsimp only [x]
    rw [(gauge_onCones d).smul _ (inv_pos.mpr hg).le,inv_mul_cancel₀ hg.ne']
  have hs : supp d x = supp d z := by
    ext i
    simp [mem_supp,x,smul_eq_mul,hg.ne']
  have hf' : 0 < f x := (hf.smul _ (inv_pos.mpr hg).le z).symm ▸ mul_pos (inv_pos.mpr hg) hz
  refine ⟨x,⟨hx,?_⟩,hf'⟩
  intro y hy he
  by_contra hn
  have hsmall : ∃ a, 0 < f a ∧ (supp d a).card < (supp d x).card := by
    rcases le_total (f y) (f x) with h | h
    · exact smaller d hp hf hx hy he hn hf' h
    · rw [supp_eq d he]
      exact smaller d hp hf hy hx he.symm (Ne.symm hn) (hf'.trans_le h) h
  obtain ⟨a,ha,hc⟩ := hsmall
  rw [hs] at hc
  exact hc.not_ge (hmin ha hc.le)

end Langlands.RealReductive.VoganLieResolution.WeightCone
