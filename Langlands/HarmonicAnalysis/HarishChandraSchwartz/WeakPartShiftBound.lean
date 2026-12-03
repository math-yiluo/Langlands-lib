import Langlands.Analysis.ShiftRecurrenceBound
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.WeakPartProjection
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.WeakPartRecurrence

/-! # Backward bounds for the unitary part of a translation recurrence -/

noncomputable section

open Polynomial
open Langlands.Analysis Langlands.HarmonicAnalysis

namespace Langlands.HarishChandraSchwartz

variable {M : Type*} [Group M]

private theorem inverse_factor_apply (a : M) {c : ℂ} (hc : c ≠ 0) (f : M → ℂ) :
    aeval (GroupAction.rightFunctions a⁻¹) (X - C c⁻¹) f =
      -c⁻¹ • GroupAction.rightFunctions a⁻¹ (aeval (GroupAction.rightFunctions a) (X - C c) f) := by
  have hci : c⁻¹ * c = 1 := inv_mul_cancel₀ hc
  funext x
  simp only [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, Pi.sub_apply, Pi.smul_apply,
    GroupAction.rightFunctions_apply, inv_mul_cancel_right, smul_eq_mul]
  linear_combination -(f (x * a⁻¹)) * hci

private theorem annihilated_by_inverse_roots (a : M) (roots : Multiset ℂ)
    (hroots : ∀ c ∈ roots, c ≠ 0) (f : M → ℂ)
    (hf : aeval (GroupAction.rightFunctions a) (roots.map fun c => X - C c).prod f = 0) :
    aeval (GroupAction.rightFunctions a⁻¹) (roots.map fun c => X - C c⁻¹).prod f = 0 := by
  induction roots using Multiset.induction_on generalizing f with
  | empty => simpa using hf
  | cons c roots ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons] at hf ⊢
    rw [mul_comm, map_mul, Module.End.mul_apply] at hf
    have h := ih (fun z hz => hroots z (Multiset.mem_cons_of_mem hz)) _ hf
    rw [map_mul, Module.End.mul_apply]
    have hcomm : Commute (aeval (GroupAction.rightFunctions a⁻¹) (X - C c⁻¹))
        (aeval (GroupAction.rightFunctions a⁻¹) (roots.map fun z => X - C z⁻¹).prod) :=
      (Commute.all _ _).map _
    have hshift : Commute
        (aeval (GroupAction.rightFunctions a⁻¹) (roots.map fun z => X - C z⁻¹).prod)
        (GroupAction.rightFunctions a⁻¹) := by
      simpa only [aeval_X] using
        (Commute.all (roots.map fun z => X - C z⁻¹).prod (X : ℂ[X])).map
          (aeval (GroupAction.rightFunctions a⁻¹))
    rw [← Module.End.mul_apply, hcomm.eq, Module.End.mul_apply,
      inverse_factor_apply a (hroots c (Multiset.mem_cons_self _ _)), map_smul,
      ← Module.End.mul_apply, hshift.eq, Module.End.mul_apply, h, map_zero, smul_zero]

/-- A forward window controls every earlier value of a recurrence whose roots have norm one.
The constant and power depend only on the number of roots with multiplicity. -/
theorem norm_le_of_unitary_translation_annihilator (a : M) (roots : Multiset ℂ)
    (hroots : ∀ c ∈ roots, ‖c‖ = 1) (f : M → ℂ)
    (hf : aeval (GroupAction.rightFunctions a) (roots.map fun c => X - C c).prod f = 0)
    (x : M) (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ j ≤ roots.card, ‖f (x * a ^ (n + j))‖ ≤ B) :
    ‖f x‖ ≤ 3 ^ roots.card * ((n : ℝ) + roots.card + 1) ^ roots.card * B := by
  have hinv := annihilated_by_inverse_roots a roots (fun c hc => by
    have hpos : 0 < ‖c‖ := by rw [hroots c hc]; exact one_pos
    exact norm_pos_iff.mp hpos) f hf
  let w := roots.toList.map Inv.inv
  let y := x * a ^ (n + roots.card)
  let u := fun k : ℕ => f (y * a⁻¹ ^ k)
  have hw : w.length = roots.card := by simp [w]
  have hwroots : ∀ c ∈ w, ‖c‖ ≤ 1 := by
    intro c hc
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
    simp [norm_inv, hroots z (by simpa using hz)]
  have hpoly : ((w.map fun c => X - C c).prod : ℂ[X]) =
      (roots.map fun c => X - C c⁻¹).prod := by
    simp only [w, List.map_map, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList,
      Function.comp_def]
  have hzero : aeval seqShift (w.map fun c => X - C c).prod u = 0 := by
    funext k
    rw [hpoly, aeval_seqShift_apply, Pi.zero_apply]
    have h := congrFun hinv (y * a⁻¹ ^ k)
    rw [aeval_rightFunctions_apply, Pi.zero_apply] at h
    simpa only [u, pow_add, mul_assoc] using h
  have hshift (k : ℕ) (hk : k ≤ roots.card) : u k = f (x * a ^ (n + (roots.card - k))) := by
    have hn : n + roots.card = n + (roots.card - k) + k := by omega
    dsimp [u, y]
    conv_lhs => rw [hn, pow_add, inv_pow, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
  have hinit (k : ℕ) (hk : k < w.length) : ‖u k‖ ≤ B := by
    rw [hshift k (by omega)]
    exact hbound _ (Nat.sub_le _ _)
  have hb := norm_le_of_aeval_seqShift_eq_zero w hwroots u hzero B hB hinit (n + roots.card)
  simpa only [u, y, inv_pow, mul_inv_cancel_right, hw, Nat.cast_add] using hb

section UniformWindow

variable {A κ : Type*} [CommGroup A] {j : A →* M} {a : A} {F : κ → M → ℂ}

/-- In a family with uniform split annihilators, a finite window of the full functions
controls the weak part at the original point with polynomial cost in the window's offset.
The window length, constant and degree are uniform in the parameter and point. -/
def UniformWeakProjectionWindowBoundStatement : Prop :=
  ∀ (j : A →* M) (a : A) (F : κ → M → ℂ), HasUniformSplitAnnihilators j a F →
    ∃ (C : ℝ) (d L : ℕ), 0 < C ∧ 0 < L ∧ ∀ ω x (n : ℕ) (B : ℝ), 0 ≤ B →
      (∀ k < L, ‖F ω (x * (j a) ^ (n + k))‖ ≤ B) →
      ‖weakPart j (F ω) x‖ ≤ C * (1 + (n : ℝ)) ^ d * B

theorem HasUniformSplitAnnihilators.exists_norm_weakPart_le_window
    (h : HasUniformSplitAnnihilators j a F) :
    ∃ (C : ℝ) (d L : ℕ), 0 < C ∧ 0 < L ∧ ∀ ω x (n : ℕ) (B : ℝ), 0 ≤ B →
      (∀ k < L, ‖F ω (x * (j a) ^ (n + k))‖ ≤ B) →
      ‖weakPart j (F ω) x‖ ≤ C * (1 + (n : ℝ)) ^ d * B := by
  obtain ⟨dw, dp, θ, pw, pp, _, hθ, hpw, hpp, hdw, hdp, hrw, hrp, hw, hp⟩ := h
  obtain ⟨cProj, hProj⟩ := exists_norm_le_sum_translates (j a) dw dp hθ
  let l := dp * (dw - 1) + dp + 1
  let D := (|cProj| + 1) * (l : ℝ)
  have hl : 0 < l := Nat.succ_pos _
  have hD : 0 < D := mul_pos (by positivity) (Nat.cast_pos.mpr hl)
  refine ⟨(3 : ℝ) ^ dw * ((dw : ℝ) + 1) ^ dw * D, dw, dw + l,
    by positivity, by omega, fun ω x n B hB hwin => ?_⟩
  let fw := weakPart j (F ω)
  have hcard : (pw ω).roots.card = dw := IsAlgClosed.card_roots_eq_natDegree.trans (hdw ω)
  have hpoly : (((pw ω).roots.map fun c => X - C c).prod : ℂ[X]) = pw ω :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hpw ω) IsAlgClosed.card_roots_eq_natDegree
  have hweak : aeval (GroupAction.rightFunctions (j a)) (((pw ω).roots.map fun c => X - C c).prod)
      fw = 0 := by
    rw [hpoly]
    exact hw ω
  have hlocal (i : ℕ) (hi : i ≤ (pw ω).roots.card) :
      ‖fw (x * j a ^ (n + i))‖ ≤ D * B := by
    have hsplit : F ω = fw + positivePart j (F ω) := (weakPart_add_positivePart j (F ω)).symm
    have hproj := hProj (pw ω) (pp ω) (hpw ω) (hpp ω) (hdw ω) (hdp ω) (hrw ω) (hrp ω)
      (F ω) fw (positivePart j (F ω)) hsplit (hw ω) (hp ω) (x * (j a) ^ (n + i))
    have hsum : (∑ k ∈ Finset.range l, ‖F ω (x * (j a) ^ (n + i) * (j a) ^ k)‖) ≤
        (l : ℝ) * B := by
      calc
        _ ≤ ∑ _k ∈ Finset.range l, B := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' := Finset.mem_range.mp hk
          rw [hcard] at hi
          rw [mul_assoc, ← pow_add, Nat.add_assoc]
          exact hwin (i + k) (by omega)
        _ = _ := by simp [nsmul_eq_mul]
    calc
      _ ≤ cProj * ∑ k ∈ Finset.range l, ‖F ω (x * j a ^ (n + i) * (j a) ^ k)‖ := hproj
      _ ≤ (|cProj| + 1) * ∑ k ∈ Finset.range l, ‖F ω (x * j a ^ (n + i) * (j a) ^ k)‖ :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self cProj]) (Finset.sum_nonneg fun _ _ =>
          norm_nonneg _)
      _ ≤ (|cProj| + 1) * ((l : ℝ) * B) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = D * B := (mul_assoc _ _ _).symm
  have hb := norm_le_of_unitary_translation_annihilator (j a) (pw ω).roots (hrw ω) fw
    hweak x n (mul_nonneg hD.le hB) hlocal
  rw [hcard] at hb
  have hbase : (n : ℝ) + (dw : ℝ) + 1 ≤ ((dw : ℝ) + 1) * (1 + (n : ℝ)) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) dw)]
  calc
    ‖fw x‖ ≤ (3 : ℝ) ^ dw * ((n : ℝ) + (dw : ℝ) + 1) ^ dw * (D * B) := hb
    _ ≤ (3 : ℝ) ^ dw * (((dw : ℝ) + 1) * (1 + (n : ℝ))) ^ dw * (D * B) := by
      gcongr
    _ = _ := by rw [mul_pow]; ring

theorem uniformWeakProjectionWindowBound :
    UniformWeakProjectionWindowBoundStatement (M := M) (A := A) (κ := κ) :=
  fun _ _ _ h => h.exists_norm_weakPart_le_window

end UniformWindow

end Langlands.HarishChandraSchwartz
