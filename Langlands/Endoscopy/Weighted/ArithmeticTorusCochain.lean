import Langlands.ClassFieldTheory.Local.CyclicClass

/-! # Cochains on a permutation module trivialized on a cyclic kernel -/

namespace Langlands.Endoscopy.Weighted.ArithmeticTorusCochain

open Langlands.ClassFieldTheory.Local

universe u v w x

section Reps

variable {H : Type v} {G : Type w} [Group H] [Group G] (ρ : H →* G)
  {n : ℕ} (χ : H →* Multiplicative (ZMod n))

/-- A chosen representative of the right coset of `ρ (ker χ)` containing `r`. -/
noncomputable def rep (r : G) : G :=
  (Quotient.mk (QuotientGroup.rightRel (χ.ker.map ρ)) r).out

theorem exists_mv (r : G) : ∃ m : H, χ m = 1 ∧ ρ m * rep ρ χ r = r := by
  have h := Quotient.mk_out (s := QuotientGroup.rightRel (χ.ker.map ρ)) r
  rw [QuotientGroup.rightRel_apply] at h
  obtain ⟨m, hm, hρm⟩ := Subgroup.mem_map.mp h
  exact ⟨m, hm, by rw [hρm, rep, inv_mul_cancel_right]⟩

/-- An element of `ker χ` carrying the chosen representative `rep ρ χ r` to `r`. -/
noncomputable def mv (r : G) : H := (exists_mv ρ χ r).choose

theorem mv_ker (r : G) : χ (mv ρ χ r) = 1 := (exists_mv ρ χ r).choose_spec.1

theorem mv_spec (r : G) : ρ (mv ρ χ r) * rep ρ χ r = r := (exists_mv ρ χ r).choose_spec.2

variable {ρ χ}

theorem rep_mul {m : H} (hm : χ m = 1) (r : G) : rep ρ χ (ρ m * r) = rep ρ χ r := by
  unfold rep
  congr 1
  apply Quotient.sound
  change QuotientGroup.rightRel (χ.ker.map ρ) _ _
  rw [QuotientGroup.rightRel_apply, mul_inv_rev, mul_inv_cancel_left, ← map_inv]
  exact Subgroup.mem_map_of_mem ρ (by simpa [MonoidHom.mem_ker] using hm)

theorem mv_translate
    (hinj : ∀ m₁ m₂ : H, χ m₁ = 1 → χ m₂ = 1 → ρ m₁ = ρ m₂ → m₁ = m₂)
    {m : H} (hm : χ m = 1) (r : G) : mv ρ χ ((ρ m)⁻¹ * r) = m⁻¹ * mv ρ χ r := by
  apply hinj _ _ (mv_ker ρ χ _) (by rw [map_mul, mv_ker, map_inv, hm, inv_one, one_mul])
  have h₁ := mv_spec ρ χ ((ρ m)⁻¹ * r)
  rw [← map_inv, rep_mul (by rw [map_inv, hm, inv_one]), map_inv] at h₁
  have h₂ := mv_spec ρ χ r
  apply mul_right_cancel (b := rep ρ χ r)
  rw [h₁, map_mul, map_inv, mul_assoc, h₂]

end Reps

section Cochain

variable {R : Type u} {H : Type v} {G : Type w} {V : Type x} [CommRing R] [Group H] [Group G]
  [AddCommGroup V] [Module R V] (ρV : Representation R H V) (ρ : H →* G)
  {n : ℕ} [NeZero n] (χ : H →* Multiplicative (ZMod n))
  (a' : G → G → V) (β : H → V) (π₀ : V)

/-- The permutation cochain of an inflated 2-cocycle, corrected on the diagonal. -/
def shifted (h : H) (r : G) : V := a' (ρ h) ((ρ h)⁻¹ * r) - β h

variable {ρV ρ χ a' β π₀}

omit [NeZero n] in
theorem shifted_mul (hρ : Function.Surjective ρ)
    (ha : ∀ h₁ h₂ h₃ : H, ρV h₁ (a' (ρ h₂) (ρ h₃)) - a' (ρ (h₁ * h₂)) (ρ h₃) +
      a' (ρ h₁) (ρ (h₂ * h₃)) - a' (ρ h₁) (ρ h₂) = 0)
    (hβ : ∀ h₁ h₂ : H, a' (ρ h₁) (ρ h₂) - cyclicCarry (χ h₁).toAdd (χ h₂).toAdd • π₀ =
      ρV h₁ (β h₂) - β (h₁ * h₂) + β h₁)
    (h₁ h₂ : H) (r : G) :
    shifted ρ a' β (h₁ * h₂) r = shifted ρ a' β h₁ r +
      ρV h₁ (shifted ρ a' β h₂ ((ρ h₁)⁻¹ * r)) -
        cyclicCarry (χ h₁).toAdd (χ h₂).toAdd • π₀ := by
  obtain ⟨h₃, hh₃⟩ := hρ ((ρ (h₁ * h₂))⁻¹ * r)
  have e₁ : (ρ h₂)⁻¹ * ((ρ h₁)⁻¹ * r) = ρ h₃ := by
    rw [hh₃, map_mul, mul_inv_rev, mul_assoc]
  have e₂ : (ρ h₁)⁻¹ * r = ρ (h₂ * h₃) := by
    rw [map_mul, ← e₁, mul_inv_cancel_left]
  simp only [shifted, e₁, map_sub]
  rw [← hh₃, e₂]
  have key := ha h₁ h₂ h₃
  have kβ := sub_eq_zero.mpr (hβ h₁ h₂)
  rw [← sub_eq_zero]
  have : a' (ρ (h₁ * h₂)) (ρ h₃) - β (h₁ * h₂) -
      (a' (ρ h₁) (ρ (h₂ * h₃)) - β h₁ + (ρV h₁ (a' (ρ h₂) (ρ h₃)) - ρV h₁ (β h₂)) -
        cyclicCarry (χ h₁).toAdd (χ h₂).toAdd • π₀) =
      -(ρV h₁ (a' (ρ h₂) (ρ h₃)) - a' (ρ (h₁ * h₂)) (ρ h₃) +
        a' (ρ h₁) (ρ (h₂ * h₃)) - a' (ρ h₁) (ρ h₂)) -
      (a' (ρ h₁) (ρ h₂) - cyclicCarry (χ h₁).toAdd (χ h₂).toAdd • π₀ -
        (ρV h₁ (β h₂) - β (h₁ * h₂) + β h₁)) := by
    abel
  rw [this, key, kβ, neg_zero, sub_zero]

theorem cyclicCarry_zero_left (b : ZMod n) : cyclicCarry 0 b = 0 := by
  unfold cyclicCarry
  rw [ZMod.val_zero, zero_add]
  exact Nat.div_eq_of_lt (ZMod.val_lt b)

theorem cyclicCarry_zero_right (a : ZMod n) : cyclicCarry a 0 = 0 := by
  unfold cyclicCarry
  rw [ZMod.val_zero, add_zero]
  exact Nat.div_eq_of_lt (ZMod.val_lt a)

variable (ρV ρ χ a' β)

/-- The correction `0`-cochain, read off from the chosen coset representatives. -/
noncomputable def corr (r : G) : V := -shifted ρ a' β (mv ρ χ r) r

/-- The cochain `shifted` corrected by the coboundary of `corr`. -/
noncomputable def corrected (h : H) (r : G) : V :=
  shifted ρ a' β h r - (ρV h (corr ρ χ a' β ((ρ h)⁻¹ * r)) - corr ρ χ a' β r)

variable {ρV ρ χ a' β}

section Hyp

variable (hρ : Function.Surjective ρ)
    (ha : ∀ h₁ h₂ h₃ : H, ρV h₁ (a' (ρ h₂) (ρ h₃)) - a' (ρ (h₁ * h₂)) (ρ h₃) +
      a' (ρ h₁) (ρ (h₂ * h₃)) - a' (ρ h₁) (ρ h₂) = 0)
    (hβ : ∀ h₁ h₂ : H, a' (ρ h₁) (ρ h₂) - cyclicCarry (χ h₁).toAdd (χ h₂).toAdd • π₀ =
      ρV h₁ (β h₂) - β (h₁ * h₂) + β h₁)
    (hinj : ∀ m₁ m₂ : H, χ m₁ = 1 → χ m₂ = 1 → ρ m₁ = ρ m₂ → m₁ = m₂)
include hρ ha hβ

include hinj in
theorem shifted_ker {m : H} (hm : χ m = 1) (r : G) :
    shifted ρ a' β m r = ρV m (corr ρ χ a' β ((ρ m)⁻¹ * r)) - corr ρ χ a' β r := by
  have hk := mv_ker ρ χ ((ρ m)⁻¹ * r)
  have hmk : m * mv ρ χ ((ρ m)⁻¹ * r) = mv ρ χ r := by
    rw [mv_translate hinj hm, mul_inv_cancel_left]
  have key := shifted_mul (π₀ := π₀) hρ ha hβ m (mv ρ χ ((ρ m)⁻¹ * r)) r
  rw [hmk, hk, hm, toAdd_one, cyclicCarry_zero_left, zero_smul, sub_zero] at key
  simp only [corr, map_neg]
  rw [key]
  abel

omit [NeZero n] in
theorem corrected_mul (h₁ h₂ : H) (r : G) :
    corrected ρV ρ χ a' β (h₁ * h₂) r = corrected ρV ρ χ a' β h₁ r +
      ρV h₁ (corrected ρV ρ χ a' β h₂ ((ρ h₁)⁻¹ * r)) -
        cyclicCarry (χ h₁).toAdd (χ h₂).toAdd • π₀ := by
  simp only [corrected]
  rw [shifted_mul hρ ha hβ]
  simp only [map_mul, mul_inv_rev, mul_assoc, map_sub, Module.End.mul_apply]
  abel

include hinj in
theorem corrected_ker {m : H} (hm : χ m = 1) (r : G) : corrected ρV ρ χ a' β m r = 0 := by
  rw [corrected, shifted_ker (π₀ := π₀) hρ ha hβ hinj hm, sub_self]

include hinj in
theorem corrected_inv {m : H} (hm : χ m = 1) (h : H) (r : G) :
    ρV m (corrected ρV ρ χ a' β h ((ρ m)⁻¹ * r)) = corrected ρV ρ χ a' β h r := by
  have e₁ := corrected_mul hρ ha hβ m h r
  rw [corrected_ker hρ ha hβ hinj hm, hm, toAdd_one, cyclicCarry_zero_left, zero_smul,
    sub_zero, zero_add] at e₁
  have hc : χ (h⁻¹ * m * h) = 1 := by simp [hm]
  have e₂ := corrected_mul hρ ha hβ h (h⁻¹ * m * h) r
  rw [corrected_ker hρ ha hβ hinj hc, hc, toAdd_one, cyclicCarry_zero_right, zero_smul,
    sub_zero, map_zero, add_zero, show h * (h⁻¹ * m * h) = m * h by group] at e₂
  rw [← e₁, e₂]

include hinj in
theorem corrected_norm {φ : H} (hφ : χ φ = Multiplicative.ofAdd 1) (hn : 2 ≤ n) (r : G) :
    ∑ i ∈ Finset.range n, ρV (φ ^ i) (corrected ρV ρ χ a' β φ ((ρ (φ ^ i))⁻¹ * r)) = π₀ := by
  have hχpow : ∀ k : ℕ, (χ (φ ^ k)).toAdd = (k : ZMod n) := by
    intro k
    rw [map_pow, hφ, ← ofAdd_nsmul, toAdd_ofAdd, nsmul_one]
  have hcarry : ∀ k : ℕ, k + 1 < n → cyclicCarry (k : ZMod n) 1 = 0 := by
    intro k hk
    unfold cyclicCarry
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_one'' (by omega)]
    exact Nat.div_eq_of_lt hk
  have hcarry' : cyclicCarry ((n - 1 : ℕ) : ZMod n) 1 = 1 := by
    unfold cyclicCarry
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_one'' (by omega),
      Nat.sub_add_cancel (by omega), Nat.div_self (by omega)]
  have step : ∀ k : ℕ, corrected ρV ρ χ a' β (φ ^ (k + 1)) r =
      corrected ρV ρ χ a' β (φ ^ k) r +
        ρV (φ ^ k) (corrected ρV ρ χ a' β φ ((ρ (φ ^ k))⁻¹ * r)) -
          cyclicCarry (k : ZMod n) 1 • π₀ := by
    intro k
    rw [pow_succ, corrected_mul hρ ha hβ, hχpow, hφ, toAdd_ofAdd]
  have low : ∀ k : ℕ, k + 1 ≤ n → corrected ρV ρ χ a' β (φ ^ k) r =
      ∑ i ∈ Finset.range k,
        ρV (φ ^ i) (corrected ρV ρ χ a' β φ ((ρ (φ ^ i))⁻¹ * r)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [pow_zero, corrected_ker hρ ha hβ hinj (map_one χ), Finset.sum_range_zero]
    | succ k ih =>
      intro hk
      rw [step, ih (by omega), hcarry k (by omega), zero_smul, sub_zero,
        Finset.sum_range_succ]
  have hzero : corrected ρV ρ χ a' β (φ ^ n) r = 0 := by
    apply corrected_ker hρ ha hβ hinj
    rw [← toAdd_eq_zero, hχpow, ZMod.natCast_self]
  have top := step (n - 1)
  rw [Nat.sub_add_cancel (show 1 ≤ n by omega), hzero, low (n - 1) (by omega), hcarry',
    one_smul] at top
  rw [show Finset.range n = Finset.range (n - 1 + 1) by rw [Nat.sub_add_cancel (by omega)],
    Finset.sum_range_succ]
  exact (sub_eq_zero.mp top.symm)

end Hyp

end Cochain

end Langlands.Endoscopy.Weighted.ArithmeticTorusCochain
