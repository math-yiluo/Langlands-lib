import Langlands.Covering.KazhdanPatterson.KPChamberSum
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Directional limits of type A chamber sums -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Langlands.KazhdanPatterson.Chambers

open Finset Filter _root_.Topology

variable {ι : Type*} [DecidableEq ι] {z : ι → ℂ} {w : ι → ι → ℂ}

/-- Change one ordered pair factor. -/
def replacePair (w : ι → ι → ℂ) (e : ι × ι) (c : ℂ) (i j : ι) : ℂ :=
  if (i, j) = e then c else w i j

private theorem replacePair_prod (e : ι × ι) (c : ℂ) (s : Finset ι) {i : ι} (hi : i ≠ e.1) :
    ∏ j ∈ s, replacePair w e c i j = ∏ j ∈ s, w i j := by
  apply prod_congr rfl
  intro j _
  exact ite_eq_right fun he => hi (congrArg Prod.fst he)

private theorem tail_replacePair (z : ι → ℂ) (w : ι → ι → ℂ) (e : ι × ι) (c : ℂ)
    (s : Finset ι) (a : ℂ) (he : e.1 ∉ s) : tail z (replacePair w e c) s a = tail z w s a := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [tail]
    rw [tail_nonempty hs, tail_nonempty hs]
    refine sum_congr rfl fun i hi => ?_
    have hn : i ≠ e.1 := fun h => he (h ▸ hi)
    unfold head
    rw [replacePair_prod e c _ hn, ih _ (erase_ssubset hi) _ (fun h => he (mem_of_mem_erase h))]

private theorem head_interpolate (z : ι → ℂ) (w : ι → ι → ℂ) (e : ι × ι) (s : Finset ι) (i : ι)
    (ih : tail z w (s.erase i) (z i) =
      w e.1 e.2 * tail z (replacePair w e 1) (s.erase i) (z i) +
      (1 - w e.1 e.2) * tail z (replacePair w e 0) (s.erase i) (z i)) :
    head z w s i = w e.1 e.2 * head z (replacePair w e 1) s i +
      (1 - w e.1 e.2) * head z (replacePair w e 0) s i := by
  unfold head
  by_cases hi : i = e.1
  · subst i
    rw [tail_replacePair z w e 1 _ _ (notMem_erase _ _),
      tail_replacePair z w e 0 _ _ (notMem_erase _ _)]
    have hp (c : ℂ) (u : Finset ι) (hu : e.2 ∉ u) :
        ∏ j ∈ u, replacePair w e c e.1 j = ∏ j ∈ u, w e.1 j := by
      refine prod_congr rfl fun j hj => ?_
      exact ite_eq_right fun (h : (e.1, j) = e) => hu ((show j = e.2 from congrArg Prod.snd h) ▸ hj)
    by_cases h : e.2 ∈ s.erase e.1
    · rw [← mul_prod_erase _ (w e.1) h, ← mul_prod_erase _ (replacePair w e 1 e.1) h,
        ← mul_prod_erase _ (replacePair w e 0 e.1) h, hp 1 _ (notMem_erase _ _),
        hp 0 _ (notMem_erase _ _)]
      simp [replacePair, mul_assoc]
    · rw [hp 0 _ h, hp 1 _ h]
      ring
  · rw [replacePair_prod e 0 _ hi, replacePair_prod e 1 _ hi, ih]
    ring

private theorem tail_interpolate (z : ι → ℂ) (w : ι → ι → ℂ) (e : ι × ι) (s : Finset ι) (a : ℂ) :
    tail z w s a = w e.1 e.2 * tail z (replacePair w e 1) s a +
      (1 - w e.1 e.2) * tail z (replacePair w e 0) s a := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [tail]
    rw [tail_nonempty hs, tail_nonempty hs, tail_nonempty hs, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [head_interpolate z w e s i (ih _ (erase_ssubset hi) _)]
    ring

/-- Interpolation in one ordered pair with every other factor fixed. -/
theorem chamberSum_interpolate (z : ι → ℂ) (w : ι → ι → ℂ) (e : ι × ι) (s : Finset ι) :
    chamberSum z w s = w e.1 e.2 * chamberSum z (replacePair w e 1) s +
      (1 - w e.1 e.2) * chamberSum z (replacePair w e 0) s := by
  unfold chamberSum
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => head_interpolate z w e s i (tail_interpolate _ _ _ _ _)

private theorem tail_scale (z : ι → ℂ) (w : ι → ι → ℂ) (t : ℂ) (s : Finset ι) (a : ℂ) :
    tail (fun i => t * z i) w s (t * a) = t⁻¹ ^ s.card * tail z w s a := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [tail]
    rw [tail_nonempty hs, tail_nonempty hs, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    unfold head
    rw [ih _ (erase_ssubset hi), ← mul_sub, mul_inv_rev, ← card_erase_add_one hi, pow_succ]
    ring

theorem chamberSum_scale (z : ι → ℂ) (w : ι → ι → ℂ) (t : ℂ) (s : Finset ι) :
    chamberSum (fun i => t * z i) w s = t⁻¹ ^ (s.card - 1) * chamberSum z w s := by
  unfold chamberSum
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  unfold head
  rw [tail_scale, card_erase_of_mem hi]
  ring

variable [Fintype ι]

/-- A nonzero sum needs at least one less nontrivial factor than there are blocks. -/
theorem card_le_of_chamberSum_ne_zero (hz : Function.Injective z) (s : Finset (ι × ι))
    (hw : ∀ i j, (i,j) ∉ s → w i j = 1) (h : chamberSum z w univ ≠ 0) :
    Fintype.card ι ≤ s.card + 1 := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  obtain ⟨i⟩ := hι
  let L : (ι → ℂ) →ₗ[ℂ] (s → ℂ) × ℂ :=
    { toFun := fun f => (fun e => f e.val.1 - f e.val.2, f i)
      map_add' := by intros; ext <;> simp; ring
      map_smul' := by intros; ext <;> simp [mul_sub] }
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hfi : f i = 0 := congrArg Prod.snd hf
    funext j
    change f j = 0
    rw [← hfi]
    by_contra hj
    apply h
    apply chamberSum_zero_of_separation hz f hj
    intro k l hkl
    apply hw
    intro hmem
    exact hkl (sub_eq_zero.mp (congrArg (fun p : (s → ℂ) × ℂ => p.1 ⟨(k,l), hmem⟩) hf))
  simpa [Module.finrank_prod, Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

/-- Pair factors normalized at zero with prescribed derivatives there. -/
def HasPairDeriv (w : ℂ → ι → ι → ℂ) (a : ι → ι → ℂ) : Prop :=
  ∀ i j, w 0 i j = 1 ∧ HasDerivAt (fun t => w t i j) (a i j) 0

private def mask (s u : Finset (ι × ι)) (w : ι → ι → ℂ) (i j : ι) : ℂ :=
  if (i, j) ∈ s then 0 else if (i, j) ∈ u then w i j else 1

private theorem mask_interpolate (z : ι → ℂ) (w : ι → ι → ℂ) (s u : Finset (ι × ι))
    (e : ι × ι) (hs : e ∉ s) (hu : e ∉ u) :
    chamberSum z (mask s (insert e u) w) univ =
      w e.1 e.2 * chamberSum z (mask s u w) univ +
      (1 - w e.1 e.2) * chamberSum z (mask (insert e s) u w) univ := by
  have h₁ : replacePair (mask s (insert e u) w) e 1 = mask s u w := by
    funext i j
    by_cases h : (i,j) = e <;> simp [replacePair, mask, h, hs, hu]
  have h₀ : replacePair (mask s (insert e u) w) e 0 = mask (insert e s) u w := by
    funext i j
    by_cases h : (i,j) = e <;> simp [replacePair, mask, h]
  have he : mask s (insert e u) w e.1 e.2 = w e.1 e.2 := by simp [mask, hs]
  rw [chamberSum_interpolate z _ e, h₀, h₁, he]

private theorem mask_limits (hz : Function.Injective z) (a : ι → ι → ℂ)
    (s u : Finset (ι × ι)) (hd : Disjoint s u) :
    ∃ v : ℂ, ∀ w : ℂ → ι → ι → ℂ, HasPairDeriv w a →
      Tendsto (fun t : ℂ => t ^ s.card *
        chamberSum (fun i => t * z i) (mask s u (w t)) univ) (𝓝[≠] 0) (𝓝 v) := by
  induction u using Finset.induction_on generalizing s with
  | empty =>
    let m := mask s ∅ a
    have hm (w : ι → ι → ℂ) : mask s ∅ w = m := by funext i j; simp [mask, m]
    by_cases he : chamberSum z m univ = 0
    · refine ⟨0, fun w _ => ?_⟩
      simp only [hm, chamberSum_scale, he, mul_zero]
      exact tendsto_const_nhds
    have hc := card_le_of_chamberSum_ne_zero hz s (w := m)
      (fun i j hij => by simp [m, mask, hij]) he
    let k := Fintype.card ι - 1
    have hk : k ≤ s.card := by unfold k; omega
    refine ⟨0 ^ (s.card - k) * chamberSum z m univ, fun w _ => ?_⟩
    have ht : Tendsto (fun t : ℂ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    refine ((ht.pow (s.card - k)).mul_const (chamberSum z m univ)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t ≠ 0 at ht
    rw [hm, chamberSum_scale, card_univ, ← mul_assoc, inv_pow, ← div_eq_mul_inv, pow_sub₀ _ ht hk]
    rfl
  | @insert e u hu ih =>
    obtain ⟨hs, hsu⟩ := disjoint_insert_right.mp hd
    obtain ⟨v₁, h₁⟩ := ih s hsu
    obtain ⟨v₀, h₀⟩ := ih (insert e s) (disjoint_insert_left.mpr ⟨hu, hsu⟩)
    refine ⟨1 * v₁ - a e.1 e.2 * v₀, fun w hw => ?_⟩
    obtain ⟨he, hder⟩ := hw e.1 e.2
    have ht : Tendsto (fun t => w t e.1 e.2) (𝓝[≠] 0) (𝓝 1) := by
      rw [← he]
      exact hder.continuousAt.continuousWithinAt
    have hd' := hder.tendsto_slope_zero
    simp only [zero_add, he, smul_eq_mul] at hd'
    refine ((ht.mul (h₁ w hw)).sub (hd'.mul (h₀ w hw))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t ≠ 0 at ht
    rw [mask_interpolate _ _ s u e hs hu, card_insert_of_notMem hs, pow_succ]
    field_simp
    ring

/-- Along a generic ray the chamber sum has a limit determined by the first
derivatives of the factors. -/
theorem chamberSum_limits (hz : Function.Injective z) (a : ι → ι → ℂ) :
    ∃ v : ℂ, ∀ w : ℂ → ι → ι → ℂ, HasPairDeriv w a →
      Tendsto (fun t : ℂ => chamberSum (fun i => t * z i) (w t) univ) (𝓝[≠] 0) (𝓝 v) := by
  obtain ⟨v, hv⟩ := mask_limits hz a ∅ univ (by simp)
  refine ⟨v, fun w hw => ?_⟩
  have he (t : ℂ) : mask ∅ univ (w t) = w t := by funext i j; simp [mask]
  simpa only [card_empty, pow_zero, one_mul, he] using hv w hw

end Langlands.KazhdanPatterson.Chambers
