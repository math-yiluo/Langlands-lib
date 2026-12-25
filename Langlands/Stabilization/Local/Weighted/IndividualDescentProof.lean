import Langlands.Stabilization.Local.Weighted.IndividualDescentStatement
import Langlands.Stabilization.Local.Weighted.DescentIndexProof

/-! # Regrouping endoscopic descent and recovering the identity summand -/

open Classical Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Weighted

namespace DescentDiagram

variable {Λ T : Type*} {U : Λ → Type*} {A : Type*} [NormedAddCommGroup A]
  [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] {H : Type*} [CommGroup H]
  (D : DescentDiagram Λ T U A H) [Fintype T]

omit [Fintype T] in
/-- A finite nonempty sum whose summands all equal `x / s.card` is `x`. -/
private theorem sum_equal_parts (s : Finset T) (hs : s.Nonempty) (a : T → ℂ) (x : ℂ)
    (h : ∀ t ∈ s, (s.card : ℂ) * a t = x) : ∑ t ∈ s, a t = x := by
  apply mul_left_cancel₀ (show (s.card : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr
    (Finset.card_pos.mpr hs).ne')
  rw [Finset.mul_sum, Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]

/-- MW II.1.14(4)–(6): the weighted coefficients of the lifts of an elliptic
Levi parameter `u` add up to `d(l)` times the weight of `u`. -/
theorem coefficient_sum (l : Λ) (u : U l) (hu : D.leviElliptic l u) :
    (∑ t with D.project l t = u,
      endoscopicFactor (D.ambientElliptic t) D.m (D.ambientIndex t) * D.e t l) =
    (descentD D.G D.R D.M (D.L l) : ℂ) *
      endoscopicFactor (D.leviElliptic l u) D.r (D.leviIndex l u) := by
  have hg := descentGeometryLaws A D.G D.R D.M (D.L l) D.hGM D.hMR (D.hGL l) (D.hLR l)
  by_cases hd : descentD D.G D.R D.M (D.L l) = 0
  · have hz (t : T) : D.e t l = 0 := by
      rw [e, hg.2.2.2 H, hd, zero_div, Complex.ofReal_zero]
    simp [hd, hz]
  obtain ⟨s, hs⟩ := D.lifts l hd u hu
  refine sum_equal_parts _ ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩ _ _ ?_
  intro t ht
  obtain rfl := (Finset.mem_filter.mp ht).2
  have ht' := (D.elliptic t).mpr (hg.2.2.1 (D.P t) (D.hGP t) (D.hPM t) (D.hPL l t hu) hd)
  obtain ⟨C, hG, hM, hL, hg', hm, hl, hr, ⟨equiv⟩⟩ := D.centers l hd t hu
  have hk := Nat.card_congr equiv
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hk
  have hk0 : Nat.card C.projection.ker ≠ 0 := by
    rw [← hk]
    exact (Finset.card_pos.mpr ⟨t, ht⟩).ne'
  have hc := ((descentIndexLaws H C).2.2.2 hk0 (hm.trans_ne D.hm)
    (hl.trans_ne (D.hl l _ hu))).2 A D.G D.R D.M (D.L l) D.hGM D.hMR (D.hGL l) (D.hLR l)
  rw [hg', hm, hl, hr, hG, hM, hL] at hc
  rw [hk, propext (iff_true_intro ht'), propext (iff_true_intro hu)]
  exact hc

variable [Fintype Λ] [∀ l, Fintype (U l)] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Regrouping the stable descent expressions by Levi spaces and projected
parameters, as in the passage from (3) to (6) in MW II.1.14. -/
theorem sum_terms (X : ∀ l, U l → V) :
    (∑ t, endoscopicFactor (D.ambientElliptic t) D.m (D.ambientIndex t) • D.terms X t) =
      ∑ l, (descentD D.G D.R D.M (D.L l) : ℂ) • D.lower D.r l (X l) := by
  simp only [terms, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_fiberwise Finset.univ (D.project l), LeviProjection.lower, Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : D.leviElliptic l u
  · rw [smul_smul, ← D.coefficient_sum l u hu, Finset.sum_smul]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [(Finset.mem_filter.mp ht).2, ite_eq_left hu, smul_smul]
  · rw [show endoscopicFactor (D.leviElliptic l u) D.r (D.leviIndex l u) = 0 by
      simp [endoscopicFactor, hu], zero_smul, smul_zero]
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [(Finset.mem_filter.mp ht).2, ite_eq_right hu, smul_zero]

omit [∀ l, Fintype (U l)] in
/-- If descent holds at every elliptic parameter other than `t₀`, equality of
the two weighted sums is the descent formula at `t₀`, which has weight one. -/
theorem identity_term (X : ∀ l, U l → V) (Y : T → V) (t₀ : T)
    (he : D.ambientElliptic t₀) (hm : D.m = 1) (hi : D.ambientIndex t₀ = 1)
    (hp : ∀ l, D.leviElliptic l (D.project l t₀))
    (hy : ∀ t, t ≠ t₀ → D.ambientElliptic t → Y t = D.terms X t) :
    ((∑ t, endoscopicFactor (D.ambientElliptic t) D.m (D.ambientIndex t) • Y t) =
      ∑ t, endoscopicFactor (D.ambientElliptic t) D.m (D.ambientIndex t) • D.terms X t) ↔
      Y t₀ = ∑ l, D.e t₀ l • X l (D.project l t₀) := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_eq_single t₀]
  · simp [endoscopicFactor, he, hm, hi, terms, hp, sub_eq_zero]
  · intro t _ ht
    by_cases h : D.ambientElliptic t
    · rw [hy t ht h, sub_self]
    · simp [endoscopicFactor, h]
  · simp

end DescentDiagram

/-- Proof of `IndividualDescentLaws`. -/
theorem individualDescentLaws : IndividualDescentLaws := by
  intro Λ _ T _ U _ A _ _ _ H _ D W _ _ R M G L E F h S J p f δ X Y formula
  obtain ⟨hamb, hg, hlevi, hl⟩ := h
  have hf : formula ↔
      ((∑ t, endoscopicFactor (D.ambientElliptic t) D.m (D.ambientIndex t) • Y t) =
        ∑ t, endoscopicFactor (D.ambientElliptic t) D.m (D.ambientIndex t) • D.terms X t) := by
    rw [D.sum_terms X]
    simp only [formula, endoscopicWeighted, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, map_sum, map_smul, hamb, hg, hlevi, hl, LeviProjection.lower, X, Y]
  constructor
  · intro hy
    apply hf.mpr
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases he : D.ambientElliptic t
    · rw [hy t he]
    · simp [endoscopicFactor, he]
  · intro t₀ he hm hi hp hy
    exact hf.trans (D.identity_term X Y t₀ he hm hi hp hy)

end Langlands.Stabilization.Local.Weighted
