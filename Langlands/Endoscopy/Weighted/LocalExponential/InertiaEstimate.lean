import Langlands.Endoscopy.Weighted.LocalExponential.LatticePeriod
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Analysis.Normed.Field.Ultra

/-! # Radius estimate by taking a product over a tame inertia orbit -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.LocalExp

variable {M Γ : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  [Group Γ] [Finite Γ] {p : ℕ} [Fact p.Prime]

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
private theorem finite_action (a : Γ →* Module.End ℤ M) (γ : Γ) : IsOfFinOrder (a γ) :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf γ, orderOf_pos γ, by
    rw [← map_pow, pow_orderOf_eq_one, map_one]⟩

private theorem cyclic_action (a : Γ →* Module.End ℤ M)
    (W : Subgroup Γ) [W.Normal] [IsCyclic (Γ ⧸ W)] (hw : IsPGroup p W)
    (hp : Module.finrank ℤ M < p.totient) :
    ∃ σ : Γ, ∀ γ : Γ, ∃ n : ℕ, a γ = (a σ) ^ n := by
  have hW (w : Γ) (h : w ∈ W) : a w = 1 := by
    obtain ⟨k,hk⟩ := hw ⟨w,h⟩
    have hk' : w ^ p ^ k = 1 := congrArg Subtype.val hk
    have hd : orderOf (a w) ∣ p ^ k :=
      orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hk', map_one])
    have hc := coprime_orderOf_lattice hp _ (finite_action a w)
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (hc.pow_left k) hd (dvd_refl _))
  obtain ⟨s,hs⟩ := IsCyclic.exists_monoid_generator (α := Γ ⧸ W)
  obtain ⟨σ,rfl⟩ := QuotientGroup.mk_surjective s
  refine ⟨σ, fun γ => ?_⟩
  obtain ⟨n,hn⟩ := hs (γ : Γ ⧸ W)
  have he : ((σ ^ n : Γ) : Γ ⧸ W) = γ := by rw [QuotientGroup.mk_pow]; exact hn
  refine ⟨n, ?_⟩
  calc
    a γ = a (σ ^ n * ((σ ^ n)⁻¹ * γ)) := by rw [mul_inv_cancel_left]
    _ = a σ ^ n := by rw [map_mul, hW _ (QuotientGroup.eq.mp he), mul_one, map_pow]

variable {L : Type*} [NormedField L]

private theorem prod_shift {m : ℕ} (u : ℕ → L) (hu : ∀ i, u (m+i) = u i) (n : ℕ) :
    ∏ i ∈ Finset.range m, u (n+i) = ∏ i ∈ Finset.range m, u i := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.succ_add, ← ih]
    obtain _ | m := m
    · simp
    rw [Finset.prod_range_succ, Finset.prod_range_succ' (fun i => u (n+i))]
    simp only [Nat.add_succ, show (n + m).succ = m.succ + n by omega, hu, add_zero]

private def below (v : M → L) (h0 : v 0 = 0)
    (hsub : ∀ x y, ‖v x‖ < 1 → ‖v y‖ < 1 → ‖v (x - y)‖ ≤ max ‖v x‖ ‖v y‖)
    (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) : AddSubgroup M :=
  AddSubgroup.ofSub {x | ‖v x‖ < r}
    ⟨0, by simp [h0, hr]⟩ (fun x hx y hy => by
      change ‖v (x + -y)‖ < r
      rw [← sub_eq_add_neg]
      exact lt_of_le_of_lt (hsub x y (lt_of_lt_of_le hx hr1) (lt_of_lt_of_le hy hr1))
        (max_lt hx hy))

theorem inertia_estimate (a : Γ →* Module.End ℤ M)
    (W : Subgroup Γ) [W.Normal] [IsCyclic (Γ ⧸ W)] (hw : IsPGroup p W)
    (s : Γ → L ≃+* L) (hisom : ∀ γ y, ‖s γ y‖ = ‖y‖)
    (e : ℕ) (hfix : ∀ y : L, (∀ γ, s γ y = y) → ‖y‖ < 1 → ‖y‖ ^ e ≤ ‖(p : L)‖)
    (hbound : ∀ m : ℕ, 0 < m → m.totient ≤ Module.finrank ℤ M → m * e + 1 < p)
    {R : ℝ} (hr : 0 < R) (hr1 : R < 1) (hrp : R ^ (p - 1) = ‖(p : L)‖)
    (v : M → L) (h0 : v 0 = 0)
    (hsub : ∀ x y, ‖v x‖ < 1 → ‖v y‖ < 1 → ‖v (x - y)‖ ≤ max ‖v x‖ ‖v y‖)
    (hmul : ∀ k : ℕ, p.Coprime k → ∀ x, ‖v x‖ < 1 → ‖v (k • x)‖ = ‖v x‖)
    (heq : ∀ γ x, v (a γ x) = s γ (v x))
    (x : M) (hx : ‖v x‖ < 1) : ‖v x‖ < R := by
  have hp : Module.finrank ℤ M < p.totient := by
    by_contra! h
    have hb := hbound p (Fact.out : p.Prime).pos h
    by_cases he : e = 0
    · have hh := hfix 0 (by simp) (by simp)
      rw [he, pow_zero, ← hrp] at hh
      exact hh.not_gt (pow_lt_one₀ hr.le hr1 (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt))
    · have := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero he)
      omega
  obtain ⟨σ,hσ⟩ := cyclic_action a W hw hp
  let U := below v h0 hsub 1 one_pos le_rfl
  let V := below v h0 hsub R hr hr1.le
  have hi (n : ℕ) (z : M) : ‖v ((a σ ^ n) z)‖ = ‖v z‖ := by
    rw [← map_pow, heq, hisom]
  have hu (z) (hz : z ∈ U) : a σ z ∈ U := by
    change ‖v (a σ z)‖ < 1
    rw [heq, hisom]
    exact hz
  have hv (z) (hz : z ∈ V) : a σ z ∈ V := by
    change ‖v (a σ z)‖ < R
    rw [heq, hisom]
    exact hz
  have hs (k : ℕ) (hk : k ∣ orderOf (a σ)) (z) (hz : z ∈ U) (h : k • z ∈ V) : z ∈ V := by
    change ‖v (k • z)‖ < R at h
    rwa [hmul k ((coprime_orderOf_lattice hp _ (finite_action a σ)).of_dvd_right hk) z hz] at h
  by_contra h
  obtain ⟨m,hm,hφ,y,hy,hny,hfy⟩ := exists_short_period U V _ (finite_action a σ) hu hv hs
    (fun hle => h (hle (show x ∈ U from hx)))
  let u := fun i : ℕ => v ((a σ ^ i) y)
  let b := ∏ i ∈ Finset.range m, u i
  have hb (γ : Γ) : s γ b = b := by
    obtain ⟨n,hn⟩ := hσ γ
    have hperiod (i : ℕ) : u (m+i) = u i := by
      unfold u
      rw [add_comm m i, pow_add, Module.End.mul_apply, hfy]
    unfold b
    rw [map_prod, ← prod_shift u hperiod n]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold u
    rw [← heq, hn, pow_add, Module.End.mul_apply]
  have hb' : ‖b‖ = ‖v y‖ ^ m := by
    simp only [b, u, norm_prod, hi, Finset.prod_const, Finset.card_range]
  have low := hfix b hb (by rw [hb']; exact pow_lt_one₀ (norm_nonneg _) hy hm.ne')
  rw [hb', ← pow_mul, ← hrp] at low
  have hk := hbound m hm hφ
  have hlt : R ^ (p - 1) < R ^ (m*e) :=
    pow_lt_pow_right_of_lt_one₀ hr hr1 (by omega)
  exact hlt.not_ge ((pow_le_pow_left₀ hr.le (le_of_not_gt hny) (m*e)).trans low)

end Langlands.Endoscopy.Weighted.LocalExp
