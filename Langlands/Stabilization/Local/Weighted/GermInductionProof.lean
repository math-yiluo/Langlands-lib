import Langlands.Stabilization.Local.Weighted.GermInductionStatement
import Langlands.Stabilization.Local.Weighted.DescentFlagProof
import Langlands.Endoscopy.Weighted.OrbitalGermProof

/-! # Induction of weighted Shalika germs -/

open Classical Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Weighted

universe a b c u v

namespace GermLeviInterval

variable {Λ E H : Type*} [SemilatticeInf Λ] [OrderTop Λ] [OrderBot Λ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CommGroup H]
  (D : GermLeviInterval Λ E H) (b : Bool)
  (hc : b = true → ∀ p l k, p ≤ k → l ≤ k →
    descentD (D.space ⊥) (D.space k) (D.space p) (D.space l) ≠ 0 →
    D.center k = D.center p ⊔ D.center l)

/- The flag identity of MW II.1.7(5) for the interval coefficients: for `l ≤ k`
only the index `p = m ⊓ k` contributes. -/
include hc in
private theorem product (m k l p : Λ) (hlk : l ≤ k) :
    D.coeff b p ⊤ m k * D.coeff b ⊥ k p l =
      if m ⊓ k = p then D.coeff b ⊥ ⊤ m l else 0 := by
  have hm : Monotone D.space := fun i j hij =>
    inf_eq_left.mp ((D.inf i j).symm.trans (congrArg D.space (inf_eq_left.mpr hij)))
  by_cases hp : p ≤ m ∧ p ≤ k
  · have h := descentFlagLaws E (D.space ⊥) (D.space ⊤) (D.space m) (D.space l)
      (D.space k) (D.space p) (hm bot_le) (hm hlk) (hm le_top) (hm bot_le)
      (hm hp.1) (hm hp.2) (hm le_top)
    have he : D.space m ⊓ D.space k = D.space p ↔ m ⊓ k = p := by
      rw [← D.inf, D.injective.eq_iff]
    cases b with
    | false =>
      simpa [coeff, hp.1, hp.2, hlk, he, apply_ite Complex.ofReal] using congrArg Complex.ofReal h.1
    | true =>
      have hs := h.2 H (D.center ⊥) (D.center m) (D.center l) (D.center k) (D.center p)
        (D.mono bot_le) (D.mono hp.1) (hc rfl p l k hp.2 hlk)
      simpa [coeff, hp.1, hp.2, hlk, he, apply_ite Complex.ofReal] using congrArg Complex.ofReal hs
  · have hne : m ⊓ k ≠ p := fun h => hp (le_inf_iff.mp h.ge)
    rw [ite_eq_right hne, coeff, ite_eq_right (fun h => hp ⟨h.1, h.2.1⟩), zero_mul]

variable [Fintype Λ]

include hc in
/-- Finite regrouping of the double induction in MW II.2.11: summing the
products of coefficients over the intermediate index `p` leaves the total
coefficient, provided the family `Y` vanishes outside `l ≤ k`. -/
theorem regroup {V : Type*} [AddCommMonoid V] [Module ℂ V] (m : Λ) (Y : Λ → Λ → V)
    (hY : ∀ l k, ¬ l ≤ k → Y l k = 0) :
    ∑ p, ∑ k, D.coeff b p ⊤ m k • ∑ l, D.coeff b ⊥ k p l • Y l k =
      ∑ l, D.coeff b ⊥ ⊤ m l • ∑ k, Y l k := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun l k => D.coeff b ⊥ ⊤ m l • Y l k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hlk : l ≤ k
  · rw [← Finset.sum_smul]
    simp only [D.product b hc m k l _ hlk, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · simp only [hY l k hlk, smul_zero, Finset.sum_const_zero]

end GermLeviInterval

/- If two finite families have the same sum and agree off `⊥`, they agree at `⊥`. -/
private theorem cancel_proper {Λ : Type*} [Bot Λ] [Fintype Λ] (x y : Λ → ℂ)
    (he : ∑ p, x p = ∑ p, y p) (h : ∀ p, p ≠ ⊥ → x p = y p) : x ⊥ = y ⊥ := by
  have hzero : ∑ p, (x p - y p) = 0 := by rw [Finset.sum_sub_distrib, he, sub_self]
  rw [Finset.sum_eq_single ⊥ (fun p _ hp => sub_eq_zero.mpr (h p hp))
    (fun h' => (h' (Finset.mem_univ _)).elim)] at hzero
  exact sub_eq_zero.mp hzero

/-- The common induction step of MW II.2.11–13 for ordinary, endoscopic and
stable germs. -/
theorem germInductionLaws : GermInductionLaws.{a, b, c, u, v} := by
  intro Λ _ _ _ _ E _ _ _ H _ D b hc m T s J g F N _ c X γm hJ hz hI htop hlower hsub hrec hd he
  have hsub' : ∀ᶠ γ in F, ∀ p k, c p ⊤ m k ≠ 0 →
      J ⊥ p ((s p k).dualMap (g k ⊤ γ)) = ∑ l, c ⊥ k p l • (s ⊥ l).dualMap (J l k (g k ⊤ γ)) := by
    refine eventually_all.mpr fun p => eventually_all.mpr fun k => ?_
    by_cases h : c p ⊤ m k = 0
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    · exact (hsub p k h).mono fun _ e _ => e
  have hrec' : ∀ᶠ γ in F, ∀ p, p ≠ ⊥ → g p m (γm γ) = X p γ := by
    refine eventually_all.mpr fun p => ?_
    by_cases h : p = ⊥
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    · exact (hrec p h).mono fun _ e _ => e
  have hX : ∀ᶠ γ in F, ∑ p, J ⊥ p (X p γ) =
      ∑ l, c ⊥ ⊤ m l • ∑ k, (s ⊥ l).dualMap (J l k (g k ⊤ γ)) := by
    filter_upwards [hsub'] with γ hγ
    rw [← D.regroup b hc m (fun l k => (s ⊥ l).dualMap (J l k (g k ⊤ γ)))
      (fun l k h => by rw [hz l k h, LinearMap.zero_apply, map_zero])]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [X, GermLeviInterval.induced, map_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : c p ⊤ m k = 0
    · simp only [c] at h
      rw [h, zero_smul, zero_smul]
    · rw [hγ p k h]
  have hu : ∀ᶠ γ in F, γ ∈ Set.univ → g ⊥ m (γm γ) = X ⊥ γ := by
    refine eventually_eq_of_geometricAt (L := N) (d := fun γ => g ⊥ m (γm γ))
      (d' := X ⊥) hd he ?_
    intro f
    have hL : ∀ᶠ γ in F, ∀ l, c ⊥ ⊤ m l ≠ 0 →
        J l ⊤ γ (s ⊥ l f) = ∑ k, J l k (g k ⊤ γ) (s ⊥ l f) := by
      refine eventually_all.mpr fun l => ?_
      by_cases h : c ⊥ ⊤ m l = 0
      · exact Eventually.of_forall fun _ hn => (hn h).elim
      · exact (hlower l h (s ⊥ l f)).mono fun _ e _ => e
    filter_upwards [hI, htop f, hL, hX, hrec'] with γ hi ht hl hx hr _
    have hsum : ∑ p, J ⊥ p (g p m (γm γ)) f = ∑ p, J ⊥ p (X p γ) f := by
      rw [← ht, hi, ← LinearMap.sum_apply, hx]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.dualMap_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases h : c ⊥ ⊤ m l = 0
      · rw [h, zero_smul, zero_smul]
      · rw [hl l h]
    have h := cancel_proper _ _ hsum (fun p hp => by rw [hr p hp])
    simpa only [hJ, LinearMap.id_apply] using h
  exact hu.mono fun γ h => h (Set.mem_univ γ)

end Langlands.Stabilization.Local.Weighted
