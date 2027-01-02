import Langlands.Representation.Hecke.SphericalShifts

/-! # The single repeated wall for a translated simple reflection -/

noncomputable section

namespace Langlands.Hecke.SphericalTranslation.Sector

open Geometry.Building Geometry.Building.AffineRootSystem

variable {V A : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
  {Ψ : Set (A →ᵃ[ℝ] ℝ)} {x : A}
  (C : Sector Ψ x) (i : C.base.support)

theorem small_simple : 0 < i.val.val C.d ∧ i.val.val C.d < 1 :=
  C.small _ (C.base.isPos_of_mem_support i.property)

theorem coord_s (a : derivativeRoots Ψ) :
    C.coord a (C.s i) = a.val C.d - i.val.val C.d * a.val (C.cor i.val) := by
  rw [coord, point, s_apply, vadd_vsub, map_sub, map_smul, smul_eq_mul]

theorem coord_s_self : C.coord i.val (C.s i) = -i.val.val C.d := by
  rw [C.coord_s, C.two_cor]; ring

private theorem other {a : derivativeRoots Ψ} (ha : C.base.IsPos a) (hne : a ≠ i.val) :
    (0 < C.coord a (C.s i) ∧ C.coord a (C.s i) < 1) ∧
    a.val C.ray + 2 ≤ a.val (C.delta i) + a.val (C.delta i) := by
  let := C.grid.red
  let := C.grid.sys.finite_derivativeRoots.to_subtype
  let P := C.grid.sys.derivativePairing
  let j := P.reflectionPerm i.val a
  have hj : C.base.IsPos j := ha.reflectionPerm i.property hne
  have he (v : V) : j.val v = a.val v - i.val.val v * a.val (C.cor i.val) := by
    change P.root (P.reflectionPerm i.val a) v = _
    rw [P.root_reflectionPerm, P.reflection_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, mul_comm]
    rfl
  constructor
  · rw [coord_s, ← he]
    exact C.small j hj
  · have h := C.ray_eval hj
    rw [he, C.two_ray] at h
    rw [delta, map_sub]
    linarith

private theorem between {u v : ℝ} {n : ℤ} (h : (u - n) * (v - n) < 0) :
    u < n ∧ (n : ℝ) < v ∨ v < n ∧ (n : ℝ) < u := by
  rcases mul_neg_iff.mp h with h | h
  · exact Or.inr ⟨sub_neg.mp h.2, sub_pos.mp h.1⟩
  · exact Or.inl ⟨sub_neg.mp h.1, sub_pos.mp h.2⟩

private theorem no_repeat {u v w : ℝ} {n : ℤ} (h : u ≤ v) (h' : v ≤ w)
    (h₁ : (u - n) * (v - n) < 0) (h₂ : (v - n) * (w - n) < 0) : False := by
  rcases between h₁ with h₁ | h₁ <;> rcases between h₂ with h₂ | h₂ <;> linarith

private theorem level_zero {u v : ℝ} {n : ℤ} (hu : 0 < u ∧ u < 1)
    (hv : -1 < v ∧ v < 1) (h : (u - n) * (v - n) < 0) : n = 0 := by
  have hh : (-1 : ℝ) < n ∧ (n : ℝ) < 1 := by
    rcases between h with h | h <;> constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
  have : (-1 : ℤ) < n ∧ n < 1 := by exact_mod_cast hh
  omega

theorem simple : C.gal.Simple (C.s i) := by
  refine ⟨C.s_sq i, Set.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
  · change C.refl i.val 0 ∈ _
    rw [C.cross_iff, coord_one, Int.cast_zero, sub_zero, sub_zero, C.coord_s_self]
    exact mul_neg_of_pos_of_neg (C.small_simple i).1 (neg_neg_of_pos (C.small_simple i).1)
  · intro g hg
    obtain ⟨a, ha, n, rfl⟩ := C.cross_repr hg
    rw [C.cross_iff, coord_one] at hg
    by_cases he : a = i.val
    · subst a
      rw [C.coord_s_self] at hg
      have h := C.small_simple i
      rw [level_zero h ⟨by linarith [h.2], by linarith [h.1]⟩ hg]
      rfl
    · obtain ⟨⟨h₁, h₂⟩, _⟩ := C.other i ha he
      have h := C.small a ha
      rw [level_zero h ⟨by linarith, h₂⟩ hg, Int.cast_zero, sub_zero, sub_zero] at hg
      exact (hg.not_ge (mul_pos h.1 h₁).le).elim

def Dominant (v : V) := ∀ a : derivativeRoots Ψ, C.base.IsPos a → 0 ≤ a.val v

theorem ray_dom : C.Dominant C.ray := fun _ h => le_trans (by norm_num) (C.ray_eval h)

theorem delta_dom : C.Dominant (C.delta i) := by
  intro a ha
  by_cases he : a = i.val
  · rw [he, C.zero_delta]
  · linarith [C.ray_eval ha, (C.other i ha he).2]

theorem coord_w_self : C.coord i.val (C.w i) = 2 - i.val.val C.d := by
  rw [w, C.t_shift.coord, C.two_ray, C.coord_s_self, sub_eq_add_neg]

theorem coord_ww (a : derivativeRoots Ψ) : C.coord a (C.w i * C.w i) =
    a.val (C.delta i) + a.val (C.delta i) + a.val C.d := by
  rw [w_sq, ((C.b_shift i).mul (C.b_shift i)).coord_self, map_add]

theorem w_ge (a : derivativeRoots Ψ) (ha : C.base.IsPos a) : a.val C.d ≤ C.coord a (C.w i) := by
  by_cases he : a = i.val
  · rw [he, C.coord_w_self]
    linarith [(C.small_simple i).2]
  · rw [w, C.t_shift.coord]
    linarith [(C.other i ha he).1.1, C.ray_eval ha, (C.small a ha).2]

theorem len_shift {g h : affineWeylGroup Ψ} {v : V} (hg : IsShift g v) (hv : C.Dominant v)
    (hh : ∀ a : derivativeRoots Ψ, C.base.IsPos a → a.val C.d ≤ C.coord a h) :
    C.gal.len (g * h) = C.gal.len g + C.gal.len h := by
  apply (C.gal.additive_iff _ _).mpr
  refine Set.disjoint_left.mpr ?_
  intro r hr hr'
  obtain ⟨a, ha, n, rfl⟩ := C.cross_repr hr
  rw [C.cross_iff, coord_one] at hr
  rw [C.cross_iff] at hr'
  refine no_repeat ?_ ?_ hr hr'
  · rw [hg.coord_self]; exact le_add_of_nonneg_left (hv _ ha)
  · rw [hg.coord, hg.coord_self]; exact add_le_add_right (hh _ ha) _

theorem len_add {g h : affineWeylGroup Ψ} {v u : V} (hg : IsShift g v) (hh : IsShift h u)
    (hv : C.Dominant v) (hu : C.Dominant u) :
    C.gal.len (g * h) = C.gal.len g + C.gal.len h := by
  apply C.len_shift hg hv
  intro a ha
  rw [hh.coord_self]; exact le_add_of_nonneg_left (hu _ ha)

theorem len_t : C.gal.len C.t = C.gal.len (C.w i) + 1 := by
  rcases C.gal.simple_step (C.simple i) C.t with h | h
  · have ht : C.refl i.val 2 ∈ C.gal.cross 1 C.t := by
      rw [C.cross_iff, coord_one, C.t_shift.coord_self, C.two_ray, Int.cast_ofNat]
      exact mul_neg_of_neg_of_pos (by linarith [(C.small_simple i).2])
        (by linarith [(C.small_simple i).1])
    have hh : C.refl i.val 2 ∈ C.gal.cross 1 (C.w i) := h.2 ht
    rw [C.cross_iff, coord_one, C.coord_w_self, Int.cast_ofNat] at hh
    exact (hh.not_ge (mul_nonneg_of_nonpos_of_nonpos (by linarith [(C.small_simple i).2])
      (by linarith [(C.small_simple i).1]))).elim
  · exact h.1.symm

theorem overlap : C.gal.cross 1 (C.w i) ∩ C.gal.cross (C.w i) (C.w i * C.w i) = {C.r i} := by
  apply Set.eq_singleton_iff_unique_mem.mpr
  have hs := C.small_simple i
  constructor
  · change C.refl i.val 1 ∈ _
    rw [Set.mem_inter_iff, C.cross_iff, C.cross_iff, coord_one, C.coord_w_self, C.coord_ww,
      C.zero_delta, zero_add, zero_add, Int.cast_one, mul_comm]
    have h := mul_neg_of_pos_of_neg (show 0 < 2 - i.val.val C.d - 1 by linarith [hs.2])
      (show i.val.val C.d - 1 < 0 by linarith [hs.2])
    exact ⟨h, h⟩
  · rintro g ⟨hg, hg'⟩
    obtain ⟨a, ha, n, rfl⟩ := C.cross_repr hg
    rw [C.cross_iff, coord_one] at hg
    rw [C.cross_iff, C.coord_ww] at hg'
    by_cases he : a = i.val
    · subst a
      rw [C.coord_w_self] at hg
      have hn : (0 : ℝ) < n ∧ (n : ℝ) < 2 := by
        rcases between hg with h | h <;> constructor <;> linarith [hs.1, hs.2]
      have : (0 : ℤ) < n ∧ n < 2 := by exact_mod_cast hn
      rw [show n = 1 by omega]; rfl
    · obtain ⟨⟨_, h₁⟩, h₂⟩ := C.other i ha he
      exfalso
      refine no_repeat (C.w_ge i a ha) ?_ hg hg'
      rw [w, C.t_shift.coord]
      linarith [(C.small a ha).1]

end Langlands.Hecke.SphericalTranslation.Sector
