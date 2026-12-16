import Langlands.Ngo.Nonstandard.RootScaling
import Mathlib.RingTheory.Flat.Basic

/-! # Matching signed roots under rational pullback -/

open Langlands.Endoscopy.Nonstandard Submodule

namespace Langlands.Ngo.Nonstandard

private theorem ratMap_injective (D : BasedDatum) : Function.Injective (ratMap D.X) :=
  Module.Flat.tensorProduct_mk_injective ℤ D.X ℚ

private theorem ratRoot_ne_zero (D : BasedDatum) (i : D.I) :
    ratMap D.X (D.datum.root i) ≠ 0 := by
  rw [← map_zero (ratMap D.X)]
  exact (ratMap_injective D).ne (D.datum.ne_zero i)

/-- On a positive rational ray there is at most one root. -/
private theorem eq_of_pos_smul (D : BasedDatum) {i j : D.I} {q : ℚ} (hq : 0 < q)
    (h : ratMap D.X (D.datum.root i) = q • ratMap D.X (D.datum.root j)) : i = j := by
  have dep : ¬ LinearIndependent ℤ ![D.datum.root i, D.datum.root j] := by
    intro hlin
    have rel : (q.den : ℤ) • D.datum.root i + (-q.num) • D.datum.root j = 0 := by
      apply ratMap_injective D
      rw [map_add, map_smul, map_smul, map_zero, h, neg_smul, natCast_zsmul,
        ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Rat.den_mul_eq_num,
        Int.cast_smul_eq_zsmul, add_neg_cancel]
    exact (Int.ofNat_ne_zero.mpr q.den_nz) ((LinearIndependent.pair_iff.mp hlin _ _ rel).1)
  rcases RootPairing.IsReduced.eq_or_eq_neg (P := D.datum) i j dep with he | he
  · exact D.datum.root.injective he
  · rw [he, map_neg] at h
    have hneg : (-1 : ℚ) = q := smul_left_injective ℚ (ratRoot_ne_zero D j)
      (by simpa only [neg_one_smul] using h)
    exact ((neg_one_lt_zero.trans hq).ne hneg).elim

private theorem carries_inverse {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] {e : V ≃ₗ[ℚ] W} {s : Set V} {t : Set W}
    (h : CarriesLines e s t) : CarriesLines e.symm t s := by
  have he := congrArg (Set.image (Submodule.map e.symm.toLinearMap)) h.symm
  simpa only [CarriesLines, Set.image_image, Submodule.map_span, Set.image_singleton,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using he

private theorem positive_match {A B : BasedDatum} (e : B.XQ ≃ₗ[ℚ] A.XQ)
    (h : CarriesLines e (B.roots Set.univ) (A.roots Set.univ)) (j : B.I) :
    ∃ (i : A.I) (q : ℚ), 0 < q ∧
      e (ratMap B.X (B.datum.root j)) = q • ratMap A.X (A.datum.root i) := by
  obtain ⟨_, ⟨i, _, rfl⟩, he⟩ := h.subset ⟨_, ⟨j, Set.mem_univ _, rfl⟩, rfl⟩
  change ℚ ∙ ratMap A.X (A.datum.root i) = ℚ ∙ e (ratMap B.X (B.datum.root j)) at he
  have hm : e (ratMap B.X (B.datum.root j)) ∈ ℚ ∙ ratMap A.X (A.datum.root i) := by
    rw [he]
    exact mem_span_singleton_self _
  obtain ⟨q, hq⟩ := mem_span_singleton.mp hm
  have hn : q ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at hq
    exact (e.map_ne_zero_iff.mpr (ratRoot_ne_zero B j)) hq.symm
  rcases hn.lt_or_gt with hneg | hpos
  · obtain ⟨k, hk⟩ := A.datum.neg_root_mem i
    refine ⟨k, -q, neg_pos.mpr hneg, ?_⟩
    rw [hk, map_neg, neg_smul_neg, hq]
  · exact ⟨i, q, hpos, hq.symm⟩

private theorem den_dvd_of_integral {q : ℚ} {m : ℕ} {z : ℤ} (h : q * m = (z : ℚ)) :
    q.den ∣ m := by
  by_cases hm : m = 0
  · rw [hm]
    exact dvd_zero _
  have he : Rat.divInt z m = q := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, div_eq_iff (Nat.cast_ne_zero.mpr hm)]
    exact h.symm
  exact Int.natCast_dvd_natCast.mp (he ▸ Rat.den_dvd z m)

/-- Evaluating at the integral coroot contributes the factor two. -/
private theorem denominator_bound (D : BasedDatum) (i : D.I) (q : ℚ) (n : ℕ)
    (h : ∃ x : D.X, n • (q • ratMap D.X (D.datum.root i)) = ratMap D.X x) :
    q.den ∣ 2 * n := by
  obtain ⟨x, hx⟩ := h
  let f := (Algebra.linearMap ℤ ℚ).comp (D.datum.coroot' i)
  let F := f.liftBaseChange ℚ
  have eval (y : D.X) : F (ratMap D.X y) = (D.datum.coroot' i y : ℚ) :=
    LinearMap.liftBaseChange_one_tmul ℚ f y
  have he := congrArg F hx
  rw [map_nsmul, map_smul, eval, eval, show D.datum.coroot' i (D.datum.root i) = 2 from
    D.datum.root_coroot_two i, nsmul_eq_mul, smul_eq_mul] at he
  apply den_dvd_of_integral (z := D.datum.coroot' i x)
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Int.cast_ofNat, mul_assoc, mul_left_comm, mul_comm]
    using he

variable {A B : BasedDatum}

/-- A positive scale satisfies both divisibility conditions, by applying the
same coroot calculation to pullback and inverse pullback. -/
theorem ScalesRoot.bounds {ψ : Isogeny A B} {i : A.I} {j : B.I} {q : ℚ}
    (h : ScalesRoot ψ i j q) : RootScaleBounds ψ i j q := by
  have hinv : ψ.pull.symm (ratMap A.X (A.datum.root i)) = q⁻¹ • ratMap B.X (B.datum.root j) := by
    apply ψ.pull.injective
    rw [LinearEquiv.apply_symm_apply, map_smul, h.2, inv_smul_smul₀ h.1.ne']
  constructor
  · intro n hn
    rw [h.2] at hn
    exact denominator_bound A i q n hn
  · intro n hn
    rw [hinv] at hn
    rw [← Rat.den_inv_of_ne_zero h.1.ne']
    exact denominator_bound B j q⁻¹ n hn

/-- The pullback matches all signed roots with positive rational scales and
controls their reduced denominators and numerators. -/
theorem rootScaling (ψ : Isogeny A B) : RootScalingStatement ψ := by
  choose σ q hq hσ using positive_match ψ.pull ψ.roots
  choose τ r hr hτ using positive_match ψ.pull.symm (carries_inverse ψ.roots)
  refine ⟨⟨σ, τ, ?_, ?_⟩, q, ?_⟩
  · intro j
    symm
    apply eq_of_pos_smul B (mul_pos (hq j) (hr (σ j)))
    rw [← smul_smul, ← hτ, ← map_smul, ← hσ, LinearEquiv.symm_apply_apply]
  · intro i
    symm
    apply eq_of_pos_smul A (mul_pos (hr i) (hq (τ i)))
    rw [← smul_smul, ← hσ, ← map_smul, ← hτ, LinearEquiv.apply_symm_apply]
  · intro j
    have h : ScalesRoot ψ (σ j) j (q j) := ⟨hq j, hσ j⟩
    exact ⟨h, h.bounds⟩

end Langlands.Ngo.Nonstandard
