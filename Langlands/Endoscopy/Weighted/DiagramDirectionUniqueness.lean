import Langlands.Endoscopy.Weighted.DiagramLatticeNorm
import Langlands.Endoscopy.Weighted.DiagramParameterNorm

/-! # Uniqueness of indivisible directions on positive rays -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramAmbient
open Nonstandard DiagramRootSymmetry DiagramCentersProof DiagramParameter
open scoped Classical

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} (C : DiagramAmbient P H G)
  (hb : T.θ.indexEquiv '' D.simple = D.simple)

/-- A functional on the quotient lies on the positive ray of the
indivisible restriction after pullback to the fixed lattice. -/
def Direction (χ : D'.X) (r : Roots C) : Prop :=
  ∃ d : ℤ, 0 < d ∧ ∀ y, D'.datum.toLinearMap χ (T.π (C.g y)) = d * r.val y

include hb

theorem small_value (r : Roots C) : ∃ y, 0 < r.val y ∧ r.val y ≤ 2 := by
  let := Fintype.ofFinite D.I
  let o := C.orbitAt hb r
  have ho : diagramRestriction C o.α = r.val := C.orbitAt_val hb r
  have hfix : diagramTwist (D := D) T.θ o.normCoroot = o.normCoroot := orbitSum_fixed T.θ o.α
  obtain ⟨y,hy⟩ := (C.fixed _).mpr hfix
  have e : r.val y = C.column o.α := by
    have hh := o.norm.on_fixed C y
    rw [hy,DiagramRootOrbit.normCoroot,pi_diagramNorm T.quotient,map_nsmul,nsmul_eq_mul,ho] at hh
    have hχ : D'.datum.toLinearMap o.χ (T.π (D.datum.coroot o.α)) = C.column o.α := by
      rw [← C.rootNorm_apply hb ho o.norm, C.rootNorm_val, C.lifts_eq ho, map_sum, LinearMap.sum_apply]
      rfl
    rw [hχ] at hh
    exact mul_left_cancel₀ (Int.ofNat_ne_zero.mpr o.length_pos.ne') hh.symm
  exact ⟨y,by rw [e]; exact (C.column_bounds hb _).1,by rw [e]; exact (C.column_bounds hb _).2⟩

private theorem coeff_le {r s : Roots C} {m n : ℤ} (hm : 0 < m) (hn : 0 < n)
    (h : ∀ y, m * r.val y = n * s.val y) : n ≤ m := by
  by_contra! hlt
  obtain ⟨y,h₁,h₂⟩ := C.small_value hb r
  have hy := h y
  have hp : 0 < s.val y := pos_of_mul_pos_right (hy ▸ mul_pos hm h₁) hn.le
  have ht : s.val y < 2 := by
    apply lt_of_mul_lt_mul_left _ hn.le
    rw [← hy]
    exact (mul_le_mul_of_nonneg_left h₂ hm.le).trans_lt (mul_lt_mul_of_pos_right hlt (by decide))
  have hs : s.val y = 1 := by omega
  have hr : r.val y = 2 := by
    rw [hs,mul_one] at hy
    by_contra! hne
    rw [show r.val y = 1 by omega, mul_one] at hy
    omega
  rw [hs,mul_one,hr] at hy
  obtain ⟨a,ha,ea⟩ := r.property
  obtain ⟨b,_,eb⟩ := s.property
  apply ha
  refine ⟨b,fun z => ?_⟩
  change diagramRestriction C a z = 2 * diagramRestriction C b z
  rw [ea,eb]
  apply mul_left_cancel₀ hm.ne'
  rw [h,← hy,mul_assoc]

theorem direction_unique {χ : D'.X} {r s : Roots C} (hr : C.Direction χ r) (hs : C.Direction χ s) :
    r = s := by
  obtain ⟨m,hm,he⟩ := hr
  obtain ⟨n,hn,hf⟩ := hs
  have h := fun y => (he y).symm.trans (hf y)
  have eq := le_antisymm (C.coeff_le hb hn hm (fun y => (h y).symm)) (C.coeff_le hb hm hn h)
  subst n
  exact Subtype.ext (LinearMap.ext fun y => mul_left_cancel₀ hm.ne' (h y))

theorem norm_direction (r : Roots C) : C.Direction (C.orbitAt hb r).χ r := by
  let o := C.orbitAt hb r
  refine ⟨o.length, by exact_mod_cast o.length_pos, fun y => ?_⟩
  rw [(C.orbitAt hb r).norm.on_fixed C, C.orbitAt_val hb]
  rfl

omit hb in
theorem Direction.nsmul {C : DiagramAmbient P H G} {χ : D'.X} {r : Roots C} (h : C.Direction χ r)
    {n : ℕ} (hn : 0 < n) : C.Direction (n • χ) r := by
  obtain ⟨d,hd,he⟩ := h
  refine ⟨n * d, mul_pos (by exact_mod_cast hn) hd, fun y => ?_⟩
  rw [map_nsmul,LinearMap.smul_apply,nsmul_eq_mul,he,mul_assoc]

end Langlands.Endoscopy.Weighted.DiagramAmbient
