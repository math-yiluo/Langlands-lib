import Langlands.Analysis.SeveralComplex.MultiplicativeSplitting
import Langlands.Analysis.SeveralComplex.RectangleFiberApproximation

/-! # Multiplicative splitting across a rectangular cut -/

open Complex Set

namespace Langlands.Analysis.SeveralComplex

section FiniteDimensional

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- In a finite-dimensional target space, rectangular Cauchy splitting has a uniform
bound given by a constant times the contour length divided by the margin. -/
theorem exists_rectangle_cauchy_split_finiteDimensional :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {S : Set E}, IsOpen S → ∀ {a b c d : ℝ}, a ≤ b → c ≤ d →
      ∀ {f : E × ℂ → A}, AnalyticOnNhd ℂ f (S ×ˢ (Icc a b ×ℂ Icc c d)) →
      ∀ ε > 0, ∀ M ≥ 0, (∀ p ∈ S ×ˢ (Icc a b ×ℂ Icc c d), ‖f p‖ ≤ M) →
        ∃ g₁ g₂ : E × ℂ → A,
          AnalyticOnNhd ℂ g₁ (S ×ˢ (Iio b ×ℂ Ioo c d)) ∧
          AnalyticOnNhd ℂ g₂ (S ×ˢ (Ioi a ×ℂ Ioo c d)) ∧
          (∀ p ∈ S ×ˢ (Ioo a b ×ℂ Ioo c d), f p = g₁ p - g₂ p) ∧
          (∀ p ∈ S ×ˢ (Iic (b - ε) ×ℂ Icc (c + ε) (d - ε)),
            ‖g₁ p‖ ≤ C * (2 * (b - a) + (d - c)) * (M / ε)) ∧
          (∀ p ∈ S ×ˢ (Ici (a + ε) ×ℂ Icc (c + ε) (d - ε)),
            ‖g₂ p‖ ≤ C * (2 * (b - a) + (d - c)) * (M / ε)) := by
  classical
  let e := (Module.finBasis ℂ A).equivFun.toContinuousLinearEquiv
  let D : ℂ := 2 * Real.pi * I
  refine ⟨‖e.symm.toContinuousLinearMap‖ * ‖D⁻¹‖ * ‖e.toContinuousLinearMap‖,
    by positivity, ?_⟩
  intro S hS a b c d hab hcd f hf ε hε M hM hbound
  have hcoord (i : Fin (Module.finrank ℂ A)) :
      AnalyticOnNhd ℂ (fun p => e (f p) i) (S ×ˢ (Icc a b ×ℂ Icc c d)) :=
    fun p hp => (((ContinuousLinearMap.proj (R := ℂ) i).comp e.toContinuousLinearMap).analyticAt
      (f p)).comp (hf p hp)
  choose u v hu hv heq hsmall using fun i =>
    exists_rectangle_cauchy_split_with_bound hS hab hcd (hcoord i)
  let W := 2 * (b - a) + (d - c)
  let B := ‖D⁻¹‖ * (W * (‖e.toContinuousLinearMap‖ * M / ε))
  have hW : 0 ≤ W := by dsimp [W]; positivity [sub_nonneg.mpr hab, sub_nonneg.mpr hcd]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hbound' (i : Fin (Module.finrank ℂ A)) (p : E × ℂ)
      (hp : p ∈ S ×ˢ (Icc a b ×ℂ Icc c d)) : ‖e (f p) i‖ ≤ ‖e.toContinuousLinearMap‖ * M :=
    (norm_le_pi_norm _ _).trans ((e.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hbound p hp) (norm_nonneg _)))
  have hu' (p : E × ℂ) (hp : p ∈ S ×ˢ (Iic (b - ε) ×ℂ Icc (c + ε) (d - ε)))
      (i : Fin (Module.finrank ℂ A)) : ‖u i p‖ ≤ B :=
    ((hsmall i) ε hε _ (by positivity) (hbound' i)).1 p hp
  have hv' (p : E × ℂ) (hp : p ∈ S ×ˢ (Ici (a + ε) ×ℂ Icc (c + ε) (d - ε)))
      (i : Fin (Module.finrank ℂ A)) : ‖v i p‖ ≤ B := by
    refine (((hsmall i) ε hε _ (by positivity) (hbound' i)).2 p hp).trans ?_
    dsimp [B, W, D]
    gcongr
    linarith
  have hsum (w : Fin (Module.finrank ℂ A) → ℂ) (hw : ∀ i, ‖w i‖ ≤ B) :
      ‖e.symm w‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖D⁻¹‖ * ‖e.toContinuousLinearMap‖ *
        W * (M / ε) := calc
    ‖e.symm w‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖w‖ := e.symm.toContinuousLinearMap.le_opNorm w
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * B :=
      mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hB).mpr hw) (norm_nonneg _)
    _ = _ := by dsimp [B]; ring
  refine ⟨fun p => e.symm (fun i => u i p), fun p => e.symm (fun i => v i p), ?_, ?_, ?_,
    fun p hp => hsum _ (hu' p hp), fun p hp => hsum _ (hv' p hp)⟩
  · intro p hp
    exact (e.symm.toContinuousLinearMap.analyticAt _).comp (AnalyticAt.pi (fun i => hu i p hp))
  · intro p hp
    exact (e.symm.toContinuousLinearMap.analyticAt _).comp (AnalyticAt.pi (fun i => hv i p hp))
  · intro p hp
    apply e.injective
    rw [map_sub, e.apply_symm_apply, e.apply_symm_apply]
    funext i
    exact heq i hp

/-- Holomorphic approximation in the rectangular coordinate with a finite-dimensional target. -/
theorem exists_analytic_approximation_on_rectangle_finiteDimensional
    {S K : Set E} (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {L : Set ℂ} (hL : IsCompact L) (hLsub : L ⊆ Ioo a b ×ℂ Ioo c d)
    {f : E × ℂ → A} (hf : AnalyticOnNhd ℂ f (S ×ˢ (Icc a b ×ℂ Icc c d)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E × ℂ → A, AnalyticOnNhd ℂ g (S ×ˢ (univ : Set ℂ)) ∧
      ∀ p ∈ K ×ˢ L, ‖f p - g p‖ < ε := by
  classical
  let e := (Module.finBasis ℂ A).equivFun.toContinuousLinearEquiv
  let η := ε / (‖e.symm.toContinuousLinearMap‖ + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  have hcoord (i : Fin (Module.finrank ℂ A)) :
      AnalyticOnNhd ℂ (fun p => e (f p) i) (S ×ˢ (Icc a b ×ℂ Icc c d)) :=
    fun p hp => (((ContinuousLinearMap.proj (R := ℂ) i).comp e.toContinuousLinearMap).analyticAt
      (f p)).comp (hf p hp)
  choose g hg hb using fun i =>
    exists_analytic_approximation_on_rectangle hS hK hKS hab hcd hL hLsub (hcoord i) hη
  refine ⟨fun p => e.symm (fun i => g i p), ?_, ?_⟩
  · intro p hp
    exact (e.symm.toContinuousLinearMap.analyticAt _).comp (AnalyticAt.pi (fun i => hg i p hp))
  · intro p hp
    let w : Fin (Module.finrank ℂ A) → ℂ := fun i => e (f p) i - g i p
    have heq : f p - e.symm (fun i => g i p) = e.symm w := by
      change f p - e.symm (fun i => g i p) = e.symm (e (f p) - fun i => g i p)
      rw [map_sub, e.symm_apply_apply]
    rw [heq]
    refine (e.symm.toContinuousLinearMap.le_opNorm w).trans_lt ?_
    have hb' : ‖w‖ ≤ η := (pi_norm_le_iff_of_nonneg hη.le).mpr (fun i => (hb i p hp).le)
    refine (mul_le_mul_of_nonneg_left hb' (norm_nonneg _)).trans_lt ?_
    have hηeq : (‖e.symm.toContinuousLinearMap‖ + 1) * η = ε := by
      dsimp [η]
      rw [mul_comm, div_mul_cancel₀ _ (by positivity)]
    nlinarith only [hηeq, hη]

end FiniteDimensional

/-- The near-identity factorization on a rectangular overlap extends across both half-strips. -/
theorem exists_rectangle_mul_split_of_small_bound
    {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [FiniteDimensional ℂ A] [CompleteSpace A]
    (h1 : ‖(1 : A)‖ ≤ 1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {s c d h : ℝ} (hcd : c ≤ d) (hh : 0 < h) :
    ∃ δ > 0, ∀ {S : Set E}, IsOpen S →
      ∀ {T : E × ℂ → A},
        AnalyticOnNhd ℂ T (S ×ˢ (Icc (s - 2 * h) (s + 2 * h) ×ℂ Icc (c - 2 * h) (d + 2 * h))) →
        (∀ p ∈ S ×ˢ (Icc (s - 2 * h) (s + 2 * h) ×ℂ Icc (c - 2 * h) (d + 2 * h)),
          ‖T p - 1‖ ≤ δ) →
        ∃ P Q : E × ℂ → A,
          AnalyticOnNhd ℂ P (S ×ˢ (Iio (s + h) ×ℂ Ioo (c - h) (d + h))) ∧
          AnalyticOnNhd ℂ Q (S ×ˢ (Ioi (s - h) ×ℂ Ioo (c - h) (d + h))) ∧
          (∀ p ∈ S ×ˢ (Iio (s + h) ×ℂ Ioo (c - h) (d + h)), IsUnit (P p)) ∧
          (∀ p ∈ S ×ˢ (Ioi (s - h) ×ℂ Ioo (c - h) (d + h)), IsUnit (Q p)) ∧
          ∀ p ∈ S ×ˢ (Ioo (s - h) (s + h) ×ℂ Ioo (c - h) (d + h)), T p * Q p = P p := by
  obtain ⟨C, hC, hsplit⟩ := exists_rectangle_cauchy_split_finiteDimensional (E := E) (A := A)
  let W := d - c + 12 * h
  have hW : 0 ≤ W := by dsimp [W]; linarith only [hcd, hh]
  let δ := h / (16 * (C * W + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, ?_⟩
  intro S hS T hT hbT
  let w (n : ℕ) := h * (1 + (1 / 2 : ℝ) ^ n)
  have hw₀ : w 0 = 2 * h := by dsimp [w]; ring
  have hw (n : ℕ) : h ≤ w n := by
    dsimp [w]
    nlinarith only [mul_nonneg hh.le (pow_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) n)]
  have hwsub (n : ℕ) : w n - w (n + 1) = h * (1 / 2 : ℝ) ^ n / 2 := by
    dsimp [w]
    rw [pow_succ]
    ring
  have hw_anti : Antitone w := antitone_nat_of_succ_le fun n =>
    sub_nonneg.mp (by rw [hwsub]; positivity)
  let L (n : ℕ) := S ×ˢ (Iic (s + w n) ×ℂ Icc (c - w n) (d + w n))
  let R (n : ℕ) := S ×ˢ (Ici (s - w n) ×ℂ Icc (c - w n) (d + w n))
  let U := S ×ˢ (Iio (s + h) ×ℂ Ioo (c - h) (d + h))
  let V := S ×ˢ (Ioi (s - h) ×ℂ Ioo (c - h) (d + h))
  let O (n : ℕ) := S ×ˢ (Icc (s - w n) (s + w n) ×ℂ Icc (c - w n) (d + w n))
  have hL : Antitone L := fun i j hij p hp =>
    ⟨hp.1, hp.2.1.trans (add_le_add_right (hw_anti hij) _),
      (sub_le_sub_left (hw_anti hij) _).trans hp.2.2.1,
      hp.2.2.2.trans (add_le_add_right (hw_anti hij) _)⟩
  have hR : Antitone R := fun i j hij p hp =>
    ⟨hp.1, (sub_le_sub_left (hw_anti hij) _).trans hp.2.1,
      (sub_le_sub_left (hw_anti hij) _).trans hp.2.2.1,
      hp.2.2.2.trans (add_le_add_right (hw_anti hij) _)⟩
  have hUL (n : ℕ) : U ⊆ L n := fun p hp =>
    ⟨hp.1, hp.2.1.le.trans (add_le_add_right (hw n) _),
      (sub_le_sub_left (hw n) _).trans hp.2.2.1.le,
      hp.2.2.2.le.trans (add_le_add_right (hw n) _)⟩
  have hVR (n : ℕ) : V ⊆ R n := fun p hp =>
    ⟨hp.1, (sub_le_sub_left (hw n) _).trans hp.2.1.le,
      (sub_le_sub_left (hw n) _).trans hp.2.2.1.le,
      hp.2.2.2.le.trans (add_le_add_right (hw n) _)⟩
  have hO (n : ℕ) : L n ∩ R n = O n :=
    Set.Subset.antisymm (fun p hp => ⟨hp.1.1, ⟨hp.2.2.1, hp.1.2.1⟩, hp.1.2.2⟩)
      (fun p hp => ⟨⟨hp.1, hp.2.1.2, hp.2.2⟩, ⟨hp.1, hp.2.1.1, hp.2.2⟩⟩)
  have hT₀ : AnalyticOnNhd ℂ T (L 0 ∩ R 0) := by
    rw [hO]
    simpa only [O, hw₀] using hT
  have hb₀ : ∀ p ∈ L 0 ∩ R 0, ‖T p - 1‖ ≤ δ := by
    rw [hO]
    simpa only [O, hw₀] using hbT
  have hfac := exists_mul_split_of_additive_splittings h1 hL hR
    (hS.prod (isOpen_Iio.reProdIm isOpen_Ioo)) (hS.prod (isOpen_Ioi.reProdIm isOpen_Ioo))
    hUL hVR hδ.le (by
    intro n f hf hbf
    rw [hO] at hf hbf
    let ε := w n - w (n + 1)
    let M := δ * (1 / 4 : ℝ) ^ n
    have hε : 0 < ε := by dsimp [ε]; rw [hwsub]; positivity
    have hwpos : 0 < w n := hh.trans_le (hw n)
    have hab : s - w n ≤ s + w n := by linarith only [hwpos]
    have hcd' : c - w n ≤ d + w n := by linarith only [hcd, hwpos]
    obtain ⟨u, v, hu, hv, huv, hbu, hbv⟩ := hsplit hS hab hcd' hf ε hε M (by positivity) hbf
    have hr : s + w n - ε = s + w (n + 1) := by dsimp [ε]; ring
    have hl : s - w n + ε = s - w (n + 1) := by dsimp [ε]; ring
    have hc : c - w n + ε = c - w (n + 1) := by dsimp [ε]; ring
    have hd : d + w n - ε = d + w (n + 1) := by dsimp [ε]; ring
    rw [hr, hc, hd] at hbu
    rw [hl, hc, hd] at hbv
    have hε' : w (n + 1) < w n := sub_pos.mp hε
    have hLu : L (n + 1) ⊆ S ×ˢ (Iio (s + w n) ×ℂ Ioo (c - w n) (d + w n)) := fun p hp =>
      ⟨hp.1, hp.2.1.trans_lt (add_lt_add_right hε' _),
        (sub_lt_sub_left hε' _).trans_le hp.2.2.1, hp.2.2.2.trans_lt (add_lt_add_right hε' _)⟩
    have hRv : R (n + 1) ⊆ S ×ˢ (Ioi (s - w n) ×ℂ Ioo (c - w n) (d + w n)) := fun p hp =>
      ⟨hp.1, (sub_lt_sub_left hε' _).trans_le hp.2.1,
        (sub_lt_sub_left hε' _).trans_le hp.2.2.1, hp.2.2.2.trans_lt (add_lt_add_right hε' _)⟩
    have hwidth : 2 * (s + w n - (s - w n)) + (d + w n - (c - w n)) ≤ W := by
      have h := hw_anti (Nat.zero_le n)
      rw [hw₀] at h
      dsimp [W]
      linarith only [h]
    have hrat : M / ε = (2 * δ / h) * (1 / 2 : ℝ) ^ n := by
      dsimp [M, ε]
      rw [hwsub, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← pow_mul, two_mul, pow_add]
      have hn : (1 / 2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [hh.ne', hn]
    have hδeq : δ * (16 * (C * W + 1)) = h := div_mul_cancel₀ _ (by positivity)
    have hbase : C * W * (2 * δ / h) ≤ 1 / 8 := by
      rw [← mul_div_assoc, div_le_iff₀ hh]
      nlinarith only [hδeq, hδ]
    have hsmall : C * (2 * (s + w n - (s - w n)) + (d + w n - (c - w n))) * (M / ε) ≤
        (1 / 2 : ℝ) ^ n / 8 := calc
      _ ≤ C * W * (M / ε) := by gcongr
      _ = (C * W * (2 * δ / h)) * (1 / 2 : ℝ) ^ n := by rw [hrat]; ring
      _ ≤ (1 / 8) * (1 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hbase (by positivity)
      _ = _ := by ring
    exact ⟨u, v, hu.mono hLu, hv.mono hRv,
      fun p hp => huv p ⟨hp.1.1, ⟨(hRv hp.2).2.1, (hLu hp.1).2.1⟩, (hLu hp.1).2.2⟩,
      fun p hp => (hbu p hp).trans hsmall, fun p hp => (hbv p hp).trans hsmall⟩) hT₀ hb₀
  obtain ⟨P, Q, hP, hQ, hPi, hQi, heq⟩ := hfac
  exact ⟨P, Q, hP, hQ, hPi, hQi, fun p hp =>
    heq p ⟨⟨hp.1, hp.2.1.2, hp.2.2⟩, ⟨hp.1, hp.2.1.1, hp.2.2⟩⟩⟩

end Langlands.Analysis.SeveralComplex
