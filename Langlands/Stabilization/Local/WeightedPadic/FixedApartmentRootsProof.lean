import Langlands.Stabilization.Local.WeightedPadic.FixedApartmentRoots

/-! # Reflections in the fixed apartment -/

noncomputable section
open Classical
open scoped RealInnerProductSpace

namespace Langlands.Stabilization.Local.WeightedPadic
open GMFamily

universe u v

namespace FixedApartment

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : Type v} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  {R : Finset E} {p : E →ₗ[ℝ] B} {r : B}

private theorem orthogonal (hR : IsRootSet R) (h0 : ∀ x ∈ R, p x ≠ 0)
    (h2 : r + r ∉ R.image p) {x y : E} (hx : x ∈ R) (hy : y ∈ R)
    (hx' : p x = r) (hy' : p y = r) (hne : x ≠ y) : ⟪x, y⟫ = 0 := by
  apply le_antisymm
  · by_contra! h
    exact h0 _ (hR.sub_mem_of_inner_pos hx hy hne h) (by rw [map_sub, hx', hy', sub_self])
  · by_contra! h
    have hn : x ≠ -y := by
      rintro rfl
      rw [map_neg, hy'] at hx'
      have hz : (2 : ℝ) • r = 0 := by
        rw [two_smul]
        exact (congrArg (· + r) hx').symm.trans (neg_add_cancel r)
      exact h0 y hy (hy'.trans ((smul_eq_zero.mp hz).resolve_left two_ne_zero))
    have hm := hR.sub_mem_of_inner_pos hx (hR.neg_mem hy) hn (by rwa [inner_neg_right, neg_pos])
    exact h2 (Finset.mem_image.mpr ⟨_, hm, by rw [sub_neg_eq_add, map_add, hx', hy']⟩)

/-- For mutually orthogonal roots, successive reflections each subtract the
coefficient computed from the original vector. -/
private theorem reflect (hR : IsRootSet R) (s : Finset E) (hs : s ⊆ R)
    (ho : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ⟪a, b⟫ = 0) (hp : ∀ a ∈ s, p a = r)
    (x : E) (hx : x ∈ R) :
    let c := ∑ a ∈ s, 2 * ⟪x, a⟫ / ⟪a, a⟫
    p x - c • r ∈ R.image p ∧ ∃ n : ℤ, c = n := by
  induction s using Finset.induction_on generalizing x with
  | empty => exact ⟨by simpa using Finset.mem_image_of_mem p hx, 0, by simp⟩
  | @insert a s ha ih =>
    have ha' := Finset.mem_insert_self a s
    have hs' : s ⊆ insert a s := Finset.subset_insert _ _
    let c := 2 * ⟪x, a⟫ / ⟪a, a⟫
    obtain ⟨k, hk⟩ := hR.2.2 a (hs ha') x hx
    obtain ⟨hm, n, hn⟩ := ih (hs'.trans hs) (fun b hb d hd => ho b (hs' hb) d (hs' hd))
      (fun b hb => hp b (hs' hb)) (x - c • a) (hR.2.1 _ (hs ha') _ hx)
    have he : (∑ b ∈ s, 2 * ⟪x - c • a, b⟫ / ⟪b, b⟫) =
        ∑ b ∈ s, 2 * ⟪x, b⟫ / ⟪b, b⟫ := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [inner_sub_left, real_inner_smul_left, ho a ha' b (hs' hb) (by rintro rfl; contradiction),
        mul_zero, sub_zero]
    rw [he, map_sub, map_smul, hp _ ha'] at hm
    rw [he] at hn
    dsimp only
    rw [Finset.sum_insert ha]
    exact ⟨by rw [add_smul, ← sub_sub]; exact hm, k + n, by rw [hk, hn, Int.cast_add]⟩

variable {σ : E ≃ₗᵢ[ℝ] E} {i : B →ₗᵢ[ℝ] E}

private theorem sum_eq (hσ : ∀ x ∈ R, σ x ∈ R)
    (hi : ∀ x, σ x = x ↔ ∃ y, i y = x) (hp : ∀ x y, ⟪p x, y⟫ = ⟪x, i y⟫)
    (s : Finset E) (hs : ∀ x, x ∈ s ↔ x ∈ R ∧ p x = r) :
    ∑ a ∈ s, a = i ((s.card : ℝ) • r) := by
  have hperm : s.image σ = s := by
    refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_image_of_injective s σ.injective).ge
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ha, hr⟩ := (hs a).mp ha
    refine (hs _).mpr ⟨hσ _ ha, ?_⟩
    apply ext_inner_right ℝ
    intro y
    rw [← hr, hp, hp]
    exact ((congrArg (fun z => ⟪σ a, z⟫) ((hi _).mpr ⟨y, rfl⟩)).symm).trans
      (σ.inner_map_map a (i y))
  have hfix : σ (∑ a ∈ s, a) = ∑ a ∈ s, a := by
    rw [map_sum]
    calc
      _ = ∑ a ∈ s.image σ, a := (Finset.sum_image (f := fun a : E => a) σ.injective.injOn).symm
      _ = _ := by rw [hperm]
  obtain ⟨y, hy⟩ := (hi _).mp hfix
  have he : p (∑ a ∈ s, a) = (s.card : ℝ) • r := by
    rw [map_sum, Finset.sum_congr rfl (g := fun _ => r) (fun a ha => ((hs _).mp ha).2),
      Finset.sum_const, Nat.cast_smul_eq_nsmul]
  rw [← hy, ← he, ← hy]
  congr 1
  apply ext_inner_right ℝ
  intro z
  rw [hp, i.inner_map_map]

private theorem no_double (hR : IsRootSet R) (hσ : ∀ x ∈ R, σ x ∈ R)
    (hi : ∀ x, σ x = x ↔ ∃ y, i y = x) (hp : ∀ x y, ⟪p x, y⟫ = ⟪x, i y⟫)
    (h0 : ∀ x ∈ R, p x ≠ 0) (hr : r ∈ R.image p) (h2 : r + r ∉ R.image p)
    (x : E) (hx : x ∈ R) :
    p x - (2 * ⟪p x, r⟫ / ⟪r, r⟫) • r ∈ R.image p ∧ ∃ n : ℤ, 2 * ⟪p x, r⟫ / ⟪r, r⟫ = n := by
  let s := R.filter fun a => p a = r
  have hs : ∀ a, a ∈ s ↔ a ∈ R ∧ p a = r := fun _ => Finset.mem_filter
  have ho : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ⟪a, b⟫ = 0 := by
    intro a ha b hb
    obtain ⟨ha, ha'⟩ := (hs _).mp ha
    obtain ⟨hb, hb'⟩ := (hs _).mp hb
    exact orthogonal hR h0 h2 ha hb ha' hb'
  have hsum := sum_eq hσ hi hp s hs
  have hinner (z : E) : (∑ a ∈ s, ⟪z, a⟫) = (s.card : ℝ) * ⟪p z, r⟫ := by
    rw [← inner_sum, hsum, map_smul, real_inner_smul_right, hp]
  have hn (a : E) (ha : a ∈ s) : ⟪a, a⟫ = (s.card : ℝ) * ⟪r, r⟫ := by
    have h := hinner a
    rw [Finset.sum_eq_single_of_mem a ha (fun b hb hba => ho _ ha _ hb (Ne.symm hba)),
      ((hs a).mp ha).2] at h
    exact h
  have hcard : (s.card : ℝ) ≠ 0 := by
    obtain ⟨a, ha, ha'⟩ := Finset.mem_image.mp hr
    exact_mod_cast (Finset.card_pos.mpr ⟨a, (hs a).mpr ⟨ha, ha'⟩⟩).ne'
  have hcoef : (∑ a ∈ s, 2 * ⟪x, a⟫ / ⟪a, a⟫) = 2 * ⟪p x, r⟫ / ⟪r, r⟫ := by
    calc
      _ = ∑ a ∈ s, 2 * ⟪x, a⟫ / ((s.card : ℝ) * ⟪r, r⟫) := by
        exact Finset.sum_congr rfl fun a ha => by rw [hn a ha]
      _ = _ := by
        rw [← Finset.sum_div, ← Finset.mul_sum, hinner, mul_left_comm,
          mul_div_mul_left _ _ hcard]
  rw [← hcoef]
  exact reflect hR s (Finset.filter_subset _ _) ho (fun a ha => ((hs a).mp ha).2) x hx

private theorem maximal_multiple {S : Finset B} (h0 : 0 ∉ S) (hr : r ∈ S) :
    ∃ n : ℕ, n • r ∈ S ∧ n • r + n • r ∉ S := by
  let s := S.filter fun y => ∃ n : ℕ, n • r = y
  have hs : r ∈ s := Finset.mem_filter.mpr ⟨hr, 1, one_smul _ _⟩
  obtain ⟨y, hy, hmax⟩ := s.exists_max_image (fun y => ‖y‖) ⟨r, hs⟩
  obtain ⟨hy, n, rfl⟩ := Finset.mem_filter.mp hy
  refine ⟨n, hy, fun h => ?_⟩
  have hle := hmax _ (Finset.mem_filter.mpr ⟨h, n + n, add_smul n n r⟩)
  have hn := norm_pos_iff.mpr (show n • r ≠ 0 from fun he => h0 (he ▸ hy))
  rw [← two_smul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hle
  linarith

end FixedApartment

open FixedApartment in
theorem fixedApartmentRoots : FixedApartmentRootsStatement.{u,v} := by
  intro E _ _ _ B _ _ _ R hR σ hσ i hi p hp h0
  have hz : 0 ∉ R.image p := by
    intro h
    obtain ⟨x, hx, hx'⟩ := Finset.mem_image.mp h
    exact h0 x hx hx'
  suffices ∀ r ∈ R.image p, ∀ y ∈ R.image p,
      y - (2 * ⟪y, r⟫ / ⟪r, r⟫) • r ∈ R.image p ∧ ∃ n : ℤ, 2 * ⟪y, r⟫ / ⟪r, r⟫ = n from
    ⟨hz, fun r hr y hy => (this r hr y hy).1, fun r hr y hy => (this r hr y hy).2⟩
  intro r hr y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨n, hn, h2⟩ := maximal_multiple hz hr
  obtain ⟨hm, k, hk⟩ := no_double hR hσ hi hp h0 hn h2 x hx
  have hn' : (n : ℝ) ≠ 0 := by
    intro he
    rw [← Nat.cast_smul_eq_nsmul ℝ, he, zero_smul] at hn
    exact hz hn
  have hc : 2 * ⟪p x, r⟫ / ⟪r, r⟫ = (2 * ⟪p x, n • r⟫ / ⟪n • r, n • r⟫) * n := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, div_mul_eq_mul_div, mul_left_comm 2, mul_comm _ (n : ℝ),
      mul_div_mul_left _ _ hn', mul_div_mul_left _ _ hn']
  rw [hc, mul_smul, Nat.cast_smul_eq_nsmul]
  exact ⟨hm, k * n, by rw [hk, Int.cast_mul, Int.cast_natCast]⟩

#check fixedApartmentRoots

end Langlands.Stabilization.Local.WeightedPadic
