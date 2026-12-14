import Langlands.Representation.RealReductive.ZuckermanWeightPositivity

/-! # Inertia of a nonsingular Hermitian form -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Module
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)

/-- The two definite dimensions give the specified signed difference. -/
def HasInertia (n : ℤ) : Prop :=
  PositiveBound (fun x => (B x x).re) n ∧ PositiveBound (fun x => -(B x x).re) (-n)

variable [FiniteDimensional ℂ V]

theorem HasInertia.unique {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {n m : ℤ}
    (hn : HasInertia B n) (hm : HasInertia B m) : n = m := by
  suffices ∀ i j, HasInertia B i → HasInertia B j → i ≤ j from
    le_antisymm (this n m hn hm) (this m n hm hn)
  rintro i j ⟨⟨U, hU, hu⟩, _⟩ ⟨_, ⟨W, hW, hw⟩⟩
  have hd : Disjoint U W := by
    refine Submodule.disjoint_def.mpr fun x hx hy => ?_
    by_contra h
    linarith [hU x hx h, hW x hy h]
  have := Submodule.finrank_add_finrank_le_of_disjoint hd
  omega

omit [FiniteDimensional ℂ V] in
private theorem hermitian_anisotropic [Nontrivial V]
    (hs : ∀ x y, conj (B x y) = B y x) (hn : ∀ x, (∀ y, B x y = 0) → x = 0) :
    ∃ x, (B x x).re ≠ 0 := by
  by_contra! h
  have hr (x y : V) : (B x y).re = 0 := by
    have he := h (x + y)
    simp only [map_add, LinearMap.add_apply, Complex.add_re, h, ← hs x y, Complex.conj_re] at he
    linarith
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  apply hx
  apply hn
  intro y
  apply Complex.ext
  · exact hr x y
  · simpa [map_smul, LinearMap.smul_apply, Complex.mul_re] using hr (Complex.I • x) y

private theorem extend_definite {x : V} (hx : (B x x).re ≠ 0)
    (hs : ∀ a b, conj (B a b) = B b a) (a : ℝ) (ha : 0 < a * (B x x).re)
    (U : Submodule ℂ V) (hu : ∀ y ∈ U, B y x = 0)
    (hp : ∀ y ∈ U, y ≠ 0 → 0 < a * (B y y).re) :
    ∃ W : Submodule ℂ V, finrank ℂ W = finrank ℂ U + 1 ∧
      ∀ y ∈ W, y ≠ 0 → 0 < a * (B y y).re := by
  have hx0 : B x x ≠ 0 := fun h => hx (by rw [h]; rfl)
  have hne : x ≠ 0 := fun h => hx0 (by rw [h]; simp)
  have hd : Disjoint U (ℂ ∙ x) := by
    refine Submodule.disjoint_def.mpr ?_
    intro y hy hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have h := hu _ hy
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    rw [(mul_eq_zero.mp h).resolve_right hx0, zero_smul]
  refine ⟨U ⊔ ℂ ∙ x, ?_, ?_⟩
  · have h := Submodule.finrank_sup_add_finrank_inf_eq U (ℂ ∙ x)
    rwa [hd.eq_bot, finrank_bot, add_zero, finrank_span_singleton hne] at h
  intro y hy hne'
  obtain ⟨u, hU, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  by_cases hc : c = 0
  · rw [hc, zero_smul, add_zero] at hne' ⊢
    exact hp u hU hne'
  have hh : B x u = 0 := by rw [← hs, hu u hU, map_zero]
  have hu' : 0 ≤ a * (B u u).re := by
    by_cases h : u = 0
    · simp [h]
    exact (hp u hU h).le
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smulₛₗ,
    hu u hU, hh, mul_zero, zero_add, add_zero, smul_eq_mul, ← mul_assoc,
    Complex.add_re, mul_add]
  rw [mul_comm (conj c) c, Complex.mul_conj, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  apply add_pos_of_nonneg_of_pos hu'
  rw [mul_left_comm a (Complex.normSq c)]
  exact mul_pos (Complex.normSq_pos.mpr hc) ha

private theorem exists_definite_split (n : ℕ) (hd : finrank ℂ V = n)
    (hs : ∀ x y, conj (B x y) = B y x) (hn : ∀ x, (∀ y, B x y = 0) → x = 0) :
    ∃ U W : Submodule ℂ V, finrank ℂ U + finrank ℂ W = n ∧
      (∀ y ∈ U, y ≠ 0 → 0 < (B y y).re) ∧ (∀ y ∈ W, y ≠ 0 → 0 < -(B y y).re) := by
  induction n generalizing V with
  | zero => exact ⟨⊥, ⊥, by simp, by simp, by simp⟩
  | succ n ih =>
    have : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank ℂ V)
    obtain ⟨x, hx⟩ := hermitian_anisotropic B hs hn
    have hx0 : B x x ≠ 0 := fun h => hx (by rw [h]; rfl)
    let f : Module.Dual ℂ V := B.flip x
    have hf : f ≠ 0 := fun h => hx0 (show f x = 0 by rw [h]; rfl)
    let K := LinearMap.ker f
    have hk : finrank ℂ K = n := Nat.succ.inj ((Module.Dual.finrank_ker_add_one_of_ne_zero hf).trans hd)
    let D := B.domRestrict₁₂ K K
    have hn' (u : K) (hu : ∀ v, D u v = 0) : u = 0 := by
      apply Subtype.ext
      apply hn
      intro v
      have hm : v - (B v x / B x x) • x ∈ K := by
        change B (v - (B v x / B x x) • x) x = 0
        rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          div_mul_cancel₀ _ hx0, sub_self]
      have h := hu ⟨_, hm⟩
      change B u.val (v - (B v x / B x x) • x) = 0 at h
      rwa [map_sub, map_smulₛₗ, (show B u.val x = 0 from u.property), smul_zero, sub_zero] at h
    obtain ⟨P, N, he, hp, hn⟩ := ih D hk (fun u v => hs u.val v.val) hn'
    let U := P.map K.subtype
    let W := N.map K.subtype
    have he' : finrank ℂ U + finrank ℂ W = n := by
      simpa only [U, W, Submodule.finrank_map_subtype_eq] using he
    have hU : ∀ u ∈ U, u ≠ 0 → 0 < (B u u).re := by
      rintro _ ⟨u, hu, rfl⟩ h
      exact hp u hu (fun e => h (by rw [e, map_zero]))
    have hW : ∀ u ∈ W, u ≠ 0 → 0 < -(B u u).re := by
      rintro _ ⟨u, hu, rfl⟩ h
      exact hn u hu (fun e => h (by rw [e, map_zero]))
    rcases lt_or_gt_of_ne hx with h | h
    · obtain ⟨T, ht, hT⟩ := extend_definite B hx hs (-1) (by simpa) W
        (by rintro _ ⟨y, _, rfl⟩; exact y.property) (by simpa using hW)
      exact ⟨U, T, by omega, hU, by simpa using hT⟩
    · obtain ⟨T, ht, hT⟩ := extend_definite B hx hs 1 (by simpa) U
        (by rintro _ ⟨y, _, rfl⟩; exact y.property) (by simpa using hU)
      exact ⟨T, W, by omega, by simpa using hT, hW⟩

theorem exists_inertia (hs : ∀ x y, conj (B x y) = B y x)
    (hn : ∀ x, (∀ y, B x y = 0) → x = 0) : ∃ n, HasInertia B n := by
  obtain ⟨U, W, hd, hu, hw⟩ := exists_definite_split B _ rfl hs hn
  exact ⟨(finrank ℂ U : ℤ) - finrank ℂ W, ⟨U, hu, by omega⟩, ⟨W, hw, by omega⟩⟩

end Langlands.RealReductive.Zuckerman
