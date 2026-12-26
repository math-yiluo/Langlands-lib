import Langlands.Algebra.PolynomialFamilyLimits
import Langlands.Stabilization.Local.Archimedean.HarishChandraCoefficientsRational
import Langlands.Stabilization.Local.Archimedean.HarishChandraMapRoots
import Langlands.Algebra.HarishChandra.BorelIndependence

/-! # Limits of the inverses of `σⱼ - 1` along a twisted torus

Let `σ` normalize a split Cartan subalgebra `𝔥`, let `Xⱼ ∈ 𝔥` be fixed by `σ` with `Re χ(Xⱼ) → ∞`
for the roots positive at a real-regular `X₀`, and let `τⱼ` act on each `𝔤_χ` by `exp χ(Xⱼ)`.
If `Cⱼ` inverts `σⱼ - 1 = τⱼ ∘ σ - 1` on the root part `𝔮`, then `Cⱼ` converges weakly to an
endomorphism `C∞` of `𝔮`, and `τⱼ ∘ C∞` tends weakly to zero. -/

noncomputable section

set_option autoImplicit false

open LieModule Filter Topology Langlands.Algebra

namespace Langlands.Stabilization.Local.Archimedean

universe v

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

/-- A weight vector of a nonzero weight lies in the root part `𝔮`. -/
theorem mem_rootSubmodule_of_mem_weightSpace {χ : H → ℂ} (hχ : χ ≠ 0) {x : L}
    (hx : x ∈ weightSpace L χ) : x ∈ rootSubmodule H :=
  (le_iSup₂ (f := fun (χ : H → ℂ) (_ : χ ≠ 0) => (weightSpace L χ : Submodule ℂ L)) χ hχ) hx

/-- `σ' - 1` is injective on `𝔮` for a regular twist `σ'`. -/
theorem eq_of_twist_sub_eq [FiniteDimensional ℂ L]
    (hH : Langlands.Algebra.HarishChandra.IsSplitCartan H) {σ' : L ≃ₗ⁅ℂ⁆ L}
    (hreg : IsRegularTwist H σ') {v w : L} (hv : v ∈ rootSubmodule H) (hw : w ∈ rootSubmodule H)
    (h : σ' v - v = σ' w - w) : v = w := by
  have hd : σ' (v - w) = v - w := by
    rw [map_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mp h
  have hH' : v - w ∈ H.toSubmodule := hreg.2 _ hd
  exact sub_eq_zero.mp
    (Submodule.disjoint_def.mp (rootSubmodule_isCompl hH).disjoint (v - w) (sub_mem hv hw) hH')

section Transport

variable [FiniteDimensional ℂ L] (σ : L ≃ₗ⁅ℂ⁆ L) (hσ : ∀ h : L, h ∈ H → σ h ∈ H)

theorem transportChar_apply_of_fixed (χ : H → ℂ) {Z : H} (hZ : σ (Z : L) = Z) :
    transportChar σ hσ χ Z = χ Z := by
  simp only [transportChar]
  congr 1
  apply Subtype.ext
  change σ.symm (Z : L) = Z
  conv_lhs => rw [← hZ]
  exact σ.symm_apply_apply _

theorem iterate_transportChar_apply_of_fixed (χ : H → ℂ) {Z : H} (hZ : σ (Z : L) = Z) (k : ℕ) :
    (transportChar σ hσ)^[k] χ Z = χ Z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', transportChar_apply_of_fixed σ hσ _ hZ, ih]

theorem transportChar_injective : Function.Injective (transportChar σ hσ) := by
  intro χ χ' h
  funext g
  have h1 : ∀ ψ : H → ℂ, transportChar σ hσ ψ ⟨σ g, hσ g g.2⟩ = ψ g := by
    intro ψ
    simp only [transportChar]
    congr 1
    apply Subtype.ext
    exact σ.symm_apply_apply _
  rw [← h1 χ, ← h1 χ', h]

theorem iterate_transportChar_ne_zero {χ : H → ℂ} (hχ : χ ≠ 0) (k : ℕ) :
    (transportChar σ hσ)^[k] χ ≠ 0 := by
  have h0 : transportChar σ hσ 0 = 0 := rfl
  intro h
  apply hχ
  apply (transportChar_injective σ hσ).iterate k
  rw [h, Function.iterate_fixed h0]

theorem iterate_mem_weightSpace {χ : H → ℂ} {x : L} (hx : x ∈ weightSpace L χ) (k : ℕ) :
    (⇑σ)^[k] x ∈ weightSpace L ((transportChar σ hσ)^[k] χ) := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact map_mem_weightSpace σ hσ ih

omit [FiniteDimensional ℂ L] in
theorem iterate_ne_zero {x : L} (hx : x ≠ 0) (k : ℕ) : (⇑σ)^[k] x ≠ 0 := by
  intro h
  apply hx
  have hinj : Function.Injective (⇑σ) := σ.injective
  apply hinj.iterate k
  rw [h, Function.iterate_fixed (map_zero σ)]

/-- The transport of characters by `σ` is periodic on each root. -/
theorem exists_iterate_transportChar_eq (hH : Langlands.Algebra.HarishChandra.IsSplitCartan H)
    {χ : H → ℂ} (hbot : weightSpace L χ ≠ ⊥) :
    ∃ m : ℕ, 0 < m ∧ (transportChar σ hσ)^[m] χ = χ := by
  classical
  obtain ⟨B⟩ := hH.nonempty_weightBasis
  obtain ⟨x, hx, hx0⟩ :=
    Langlands.Algebra.HarishChandra.exists_ne_zero_of_weightSpace_ne_bot hbot
  have hne : ∀ k, weightSpace L ((transportChar σ hσ)^[k] χ) ≠ ⊥ := fun k =>
    Langlands.Algebra.HarishChandra.weightSpace_ne_bot_of_mem (iterate_mem_weightSpace σ hσ hx k) (iterate_ne_zero σ hx0 k)
  choose f hf using fun k => B.exists_index (hne k)
  obtain ⟨p, q, hpq, hfpq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hpq' : (transportChar σ hσ)^[p] χ = (transportChar σ hσ)^[q] χ := by
    rw [← hf p, ← hf q, hfpq]
  have key : ∀ a b : ℕ, a < b → (transportChar σ hσ)^[a] χ = (transportChar σ hσ)^[b] χ →
      ∃ m : ℕ, 0 < m ∧ (transportChar σ hσ)^[m] χ = χ := by
    intro a b hab h
    refine ⟨b - a, Nat.sub_pos_of_lt hab, ?_⟩
    apply (transportChar_injective σ hσ).iterate a
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hab.le, h]
  rcases lt_or_gt_of_ne hpq with h | h
  · exact key p q h hpq'
  · exact key q p h hpq'.symm

/-- On a root `χ` with `T^m χ = χ`, the power `σ^m` acts on the line `𝔤_χ` by a nonzero scalar. -/
theorem exists_iterate_eq_smul (hH : Langlands.Algebra.HarishChandra.IsSplitCartan H)
    {χ : H → ℂ} (hχ : χ ≠ 0) (hbot : weightSpace L χ ≠ ⊥) {m : ℕ}
    (hm : (transportChar σ hσ)^[m] χ = χ) {x : L} (hx : x ∈ weightSpace L χ) :
    ∃ c : ℂ, c ≠ 0 ∧ (⇑σ)^[m] x = c • x := by
  by_cases hx0 : x = 0
  · exact ⟨1, one_ne_zero, by rw [hx0, one_smul, Function.iterate_fixed (map_zero σ)]⟩
  have hmem : (⇑σ)^[m] x ∈ weightSpace L χ := by
    have := iterate_mem_weightSpace σ hσ hx m
    rwa [hm] at this
  have hv : (⟨x, hx⟩ : weightSpace L χ) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hv).mp (hH.finrank_weightSpace χ hχ hbot)
    ⟨(⇑σ)^[m] x, hmem⟩
  have hc' : c • x = (⇑σ)^[m] x := congrArg Subtype.val hc
  refine ⟨c, ?_, hc'.symm⟩
  rintro rfl
  rw [zero_smul] at hc'
  exact iterate_ne_zero σ hx0 m hc'.symm

include hσ in
/-- The iterates of a twist `τ' ∘ σ` on a weight vector, when `τ'` acts on `𝔤_ψ` by
`exp ψ(Z)` and `Z` is fixed by `σ`. -/
theorem iterate_twist_apply {Z : H} (hZ : σ (Z : L) = Z) {τ' : L ≃ₗ⁅ℂ⁆ L}
    (hτ' : IsWeightExponential H Z τ') {χ : H → ℂ} {x : L} (hx : x ∈ weightSpace L χ) (k : ℕ) :
    τ' ((⇑σ)^[k + 1] x) = Complex.exp (χ Z) • (⇑σ)^[k + 1] x := by
  rw [hτ' _ _ (iterate_mem_weightSpace σ hσ hx (k + 1)),
    iterate_transportChar_apply_of_fixed σ hσ χ hZ]

include hσ in
/-- The basic identity: on a weight vector `x` of a root `χ` with `T^m χ = χ` and
`σ^m x = c x`, the inverse `C` of `σ' - 1 = τ' ∘ σ - 1` on `𝔮` satisfies
`(e^m c - 1) C x = ∑_{k < m} e^k σ^k x`, where `e = exp χ(Z)`. -/
theorem twist_inverse_smul_eq_sum (hH : Langlands.Algebra.HarishChandra.IsSplitCartan H)
    {Z : H} (hZ : σ (Z : L) = Z) {τ' : L ≃ₗ⁅ℂ⁆ L} (hτ' : IsWeightExponential H Z τ')
    (hreg : IsRegularTwist H (σ.trans τ')) (C : Module.End ℂ (rootSubmodule H))
    (hC : ∀ y : rootSubmodule H, (σ.trans τ') (C y : L) - (C y : L) = y)
    {χ : H → ℂ} (hχ : χ ≠ 0) {m : ℕ} {c : ℂ} {x : L} (hx : x ∈ weightSpace L χ)
    (hc : (⇑σ)^[m] x = c • x) :
    (Complex.exp (χ Z) ^ m * c - 1) • (C ⟨x, mem_rootSubmodule_of_mem_weightSpace hχ hx⟩ : L) =
      ∑ k ∈ Finset.range m, Complex.exp (χ Z) ^ k • (⇑σ)^[k] x := by
  set e := Complex.exp (χ Z)
  have hmemk : ∀ k, (⇑σ)^[k] x ∈ rootSubmodule H := fun k =>
    mem_rootSubmodule_of_mem_weightSpace (iterate_transportChar_ne_zero σ hσ hχ k)
      (iterate_mem_weightSpace σ hσ hx k)
  apply eq_of_twist_sub_eq hH hreg (Submodule.smul_mem _ _ (C _).2)
    (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hmemk k))
  rw [map_smul, ← smul_sub, hC, map_sum, ← Finset.sum_sub_distrib]
  have hstep : ∀ k, (σ.trans τ') (e ^ k • (⇑σ)^[k] x) - e ^ k • (⇑σ)^[k] x =
      e ^ (k + 1) • (⇑σ)^[k + 1] x - e ^ k • (⇑σ)^[k] x := by
    intro k
    rw [map_smul, LieEquiv.trans_apply, ← Function.iterate_succ_apply' (⇑σ) k x,
      iterate_twist_apply σ hσ hZ hτ' hx k, smul_smul, pow_succ]
  rw [Finset.sum_congr rfl fun k _ => hstep k,
    Finset.sum_range_sub (fun k => e ^ k • (⇑σ)^[k] x) m, hc]
  simp only [pow_zero, Function.iterate_zero, id_eq, one_smul, smul_smul, sub_smul]

end Transport

section Limits

variable [FiniteDimensional ℂ L]

theorem tendsto_exp_of_tendsto_re_atBot {ι : Type*} {l : Filter ι} {z : ι → ℂ}
    (h : Tendsto (fun i => (z i).re) l atBot) : Tendsto (fun i => Complex.exp (z i)) l (𝓝 0) :=
  Complex.tendsto_exp_comap_re_atBot.comp (tendsto_comap_iff.mpr h)

/-- On a root vector of a root `χ` with `Re χ(Xⱼ) → ∞`, the inverses `Cⱼ` of `σⱼ - 1` tend weakly
to zero. -/
theorem weakTendsto_twistInverse_of_pos (hH : Langlands.Algebra.HarishChandra.IsSplitCartan H)
    (σ : L ≃ₗ⁅ℂ⁆ L) (hσ : ∀ h : L, h ∈ H → σ h ∈ H) {X : ℕ → H}
    (hX : ∀ j, σ (X j : L) = X j) {τ : ℕ → L ≃ₗ⁅ℂ⁆ L}
    (hτ : ∀ j, IsWeightExponential H (X j) (τ j)) (hreg : ∀ j, IsRegularTwist H (σ.trans (τ j)))
    (C : ℕ → Module.End ℂ (rootSubmodule H))
    (hC : ∀ j (y : rootSubmodule H), (σ.trans (τ j)) (C j y : L) - (C j y : L) = y)
    {χ : H → ℂ} (hχ : χ ≠ 0) (hbot : weightSpace L χ ≠ ⊥)
    (hpos : Tendsto (fun j => (χ (X j)).re) atTop atTop) {x : L} (hx : x ∈ weightSpace L χ) :
    WeakTendsto (fun j => C j ⟨x, mem_rootSubmodule_of_mem_weightSpace hχ hx⟩) atTop 0 := by
  obtain ⟨m, hm0, hm⟩ := exists_iterate_transportChar_eq σ hσ hH hbot
  obtain ⟨c, hc0, hc⟩ := exists_iterate_eq_smul σ hσ hH hχ hbot hm hx
  set y : rootSubmodule H := ⟨x, mem_rootSubmodule_of_mem_weightSpace hχ hx⟩ with hy
  have hid := fun j => twist_inverse_smul_eq_sum σ hσ hH (hX j) (hτ j) (hreg j) (C j) (hC j) hχ
    hx hc
  have hw : Tendsto (fun j => Complex.exp (-χ (X j))) atTop (𝓝 0) := by
    apply tendsto_exp_of_tendsto_re_atBot
    simpa only [Complex.neg_re] using tendsto_neg_atBot_iff.mpr hpos
  have hden : Tendsto (fun j => c - Complex.exp (-χ (X j)) ^ m) atTop (𝓝 c) := by
    have := (tendsto_const_nhds (x := c)).sub (hw.pow m)
    rwa [zero_pow hm0.ne', sub_zero] at this
  have hev : ∀ᶠ j in atTop, (C j y : L) = ∑ k ∈ Finset.range m,
      ((c - Complex.exp (-χ (X j)) ^ m)⁻¹ * Complex.exp (-χ (X j)) ^ (m - k)) • (⇑σ)^[k] x := by
    filter_upwards [hden.eventually_ne hc0] with j hj
    set e := Complex.exp (χ (X j))
    set w := Complex.exp (-χ (X j))
    have hew : w * e = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hl : w ^ m * (e ^ m * c - 1) = c - w ^ m := by
      have : w ^ m * e ^ m = 1 := by rw [← mul_pow, hew, one_pow]
      linear_combination c * this
    have hr : ∀ k ∈ Finset.range m, w ^ m * e ^ k = w ^ (m - k) := by
      intro k hk
      have hk' : k ≤ m := (Finset.mem_range.mp hk).le
      have : w ^ m = w ^ (m - k) * w ^ k := by rw [← pow_add, Nat.sub_add_cancel hk']
      rw [this, mul_assoc, ← mul_pow, hew, one_pow, mul_one]
    have h2 : (c - w ^ m) • (C j y : L) = ∑ k ∈ Finset.range m, w ^ (m - k) • (⇑σ)^[k] x := by
      rw [← hl, ← smul_smul, hid j, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [smul_smul, hr k hk]
    rw [← inv_smul_smul₀ hj (C j y : L), h2, Finset.smul_sum]
    simp only [smul_smul]
  have hlim := weakTendsto_sum_smul (l := atTop) (Finset.range m)
    (c := fun j k => (c - Complex.exp (-χ (X j)) ^ m)⁻¹ * Complex.exp (-χ (X j)) ^ (m - k))
    (c₀ := fun _ => 0) (fun k hk => by
      have := (hden.inv₀ hc0).mul (hw.pow (m - k))
      rwa [zero_pow (Nat.sub_pos_of_lt (Finset.mem_range.mp hk)).ne', mul_zero] at this)
    (fun k => (⇑σ)^[k] x)
  simp only [zero_smul, Finset.sum_const_zero] at hlim
  apply WeakTendsto.of_coe
  rw [Submodule.coe_zero]
  exact hlim.congr' (hev.mono fun j hj => hj.symm)

/-- On a root vector `x` of a root `χ` with `Re χ(Xⱼ) → -∞`, the inverses `Cⱼ` of `σⱼ - 1` tend
weakly to `-x`. -/
theorem weakTendsto_twistInverse_of_neg (hH : Langlands.Algebra.HarishChandra.IsSplitCartan H)
    (σ : L ≃ₗ⁅ℂ⁆ L) (hσ : ∀ h : L, h ∈ H → σ h ∈ H) {X : ℕ → H}
    (hX : ∀ j, σ (X j : L) = X j) {τ : ℕ → L ≃ₗ⁅ℂ⁆ L}
    (hτ : ∀ j, IsWeightExponential H (X j) (τ j)) (hreg : ∀ j, IsRegularTwist H (σ.trans (τ j)))
    (C : ℕ → Module.End ℂ (rootSubmodule H))
    (hC : ∀ j (y : rootSubmodule H), (σ.trans (τ j)) (C j y : L) - (C j y : L) = y)
    {χ : H → ℂ} (hχ : χ ≠ 0) (hbot : weightSpace L χ ≠ ⊥)
    (hneg : Tendsto (fun j => (χ (X j)).re) atTop atBot) {x : L} (hx : x ∈ weightSpace L χ) :
    WeakTendsto (fun j => C j ⟨x, mem_rootSubmodule_of_mem_weightSpace hχ hx⟩) atTop
      (-⟨x, mem_rootSubmodule_of_mem_weightSpace hχ hx⟩) := by
  obtain ⟨m, hm0, hm⟩ := exists_iterate_transportChar_eq σ hσ hH hbot
  obtain ⟨c, -, hc⟩ := exists_iterate_eq_smul σ hσ hH hχ hbot hm hx
  set y : rootSubmodule H := ⟨x, mem_rootSubmodule_of_mem_weightSpace hχ hx⟩ with hy
  have hid := fun j => twist_inverse_smul_eq_sum σ hσ hH (hX j) (hτ j) (hreg j) (C j) (hC j) hχ
    hx hc
  have he : Tendsto (fun j => Complex.exp (χ (X j))) atTop (𝓝 0) :=
    tendsto_exp_of_tendsto_re_atBot hneg
  have hden : Tendsto (fun j => Complex.exp (χ (X j)) ^ m * c - 1) atTop (𝓝 (-1)) := by
    have := ((he.pow m).mul_const c).sub_const 1
    rwa [zero_pow hm0.ne', zero_mul, zero_sub] at this
  have hm1 : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hev : ∀ᶠ j in atTop, (C j y : L) = ∑ k ∈ Finset.range m,
      ((Complex.exp (χ (X j)) ^ m * c - 1)⁻¹ * Complex.exp (χ (X j)) ^ k) • (⇑σ)^[k] x := by
    filter_upwards [hden.eventually_ne hm1] with j hj
    rw [← inv_smul_smul₀ hj (C j y : L), hid j, Finset.smul_sum]
    simp only [smul_smul]
  have hlim := weakTendsto_sum_smul (l := atTop) (Finset.range m)
    (c := fun j k => (Complex.exp (χ (X j)) ^ m * c - 1)⁻¹ * Complex.exp (χ (X j)) ^ k)
    (c₀ := fun k => (-1 : ℂ)⁻¹ * 0 ^ k) (fun k _ => (hden.inv₀ hm1).mul (he.pow k))
    (fun k => (⇑σ)^[k] x)
  have hsum : ∑ k ∈ Finset.range m, ((-1 : ℂ)⁻¹ * 0 ^ k) • (⇑σ)^[k] x = -x := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0.ne'
    rw [Finset.sum_range_succ']
    simp
  rw [hsum] at hlim
  apply WeakTendsto.of_coe
  rw [Submodule.coe_neg]
  exact hlim.congr' (hev.mono fun j hj => hj.symm)

/-- The inverses `Cⱼ` of `σⱼ - 1` on `𝔮` converge weakly to an endomorphism `C∞` of `𝔮`, and
`τⱼ ∘ C∞` tends weakly to zero. -/
theorem exists_weakLimit_twistInverse (hH : Langlands.Algebra.HarishChandra.IsSplitCartan H)
    (σ : L ≃ₗ⁅ℂ⁆ L) (hσ : ∀ h : L, h ∈ H → σ h ∈ H) (X₀ : H)
    (hX₀ : Langlands.Algebra.HarishChandra.IsRealRegular H X₀) {X : ℕ → H}
    (hX : ∀ j, σ (X j : L) = X j)
    (hgrow : ∀ χ ∈ cartanRoots H, 0 < (χ X₀).re → Tendsto (fun j => (χ (X j)).re) atTop atTop)
    {τ : ℕ → L ≃ₗ⁅ℂ⁆ L} (hτ : ∀ j, IsWeightExponential H (X j) (τ j))
    (hreg : ∀ j, IsRegularTwist H (σ.trans (τ j))) (C : ℕ → Module.End ℂ (rootSubmodule H))
    (hC : ∀ j (y : rootSubmodule H), (σ.trans (τ j)) (C j y : L) - (C j y : L) = y) :
    ∃ Cinf : Module.End ℂ (rootSubmodule H), WeakTendsto C atTop Cinf ∧
      ∀ ρ : ℕ → Module.End ℂ (rootSubmodule H), (∀ j (y : rootSubmodule H), (ρ j y : L) = τ j y) →
        WeakTendsto (fun j => ρ j ∘ₗ Cinf) atTop 0 := by
  classical
  obtain ⟨B⟩ := hH.nonempty_weightBasis
  have hroot : ∀ χ : H → ℂ, ∀ hχ : χ ≠ 0, weightSpace L χ ≠ ⊥ →
      ∀ x : L, ∀ hx : x ∈ weightSpace L χ, ∃ y : rootSubmodule H,
        WeakTendsto (fun j => C j ⟨x, mem_rootSubmodule_of_mem_weightSpace hχ hx⟩) atTop y ∧
        ∀ ρ : ℕ → Module.End ℂ (rootSubmodule H),
          (∀ j (y : rootSubmodule H), (ρ j y : L) = τ j y) →
          WeakTendsto (fun j => ρ j y) atTop 0 := by
    intro χ hχ hbot x hx
    rcases lt_or_gt_of_ne (hX₀ χ hχ hbot) with hlt | hgt
    · have hnegroot : -χ ∈ cartanRoots H := by
        obtain ⟨a, ha⟩ := B.exists_index hbot
        obtain ⟨a', ha'⟩ := B.exists_neg hH a (by rw [ha]; exact hχ)
        refine ⟨neg_ne_zero.mpr hχ, ?_⟩
        have := B.weightSpace_ne_bot a'
        rwa [ha', LinearMap.coe_neg, ha] at this
      have hgrow' := hgrow (-χ) hnegroot (by
        simp only [Pi.neg_apply, Complex.neg_re]
        linarith)
      have hneg : Tendsto (fun j => (χ (X j)).re) atTop atBot := by
        simp only [Pi.neg_apply, Complex.neg_re] at hgrow'
        exact tendsto_neg_atTop_iff.mp hgrow'
      refine ⟨_, weakTendsto_twistInverse_of_neg hH σ hσ hX hτ hreg C hC hχ hbot hneg hx,
        fun ρ hρ => ?_⟩
      have h := weakTendsto_smul_const (tendsto_exp_of_tendsto_re_atBot hneg).neg x
      rw [neg_zero, zero_smul] at h
      apply WeakTendsto.of_coe
      rw [Submodule.coe_zero]
      refine h.congr' (Eventually.of_forall fun j => ?_)
      have hj : (ρ j (-⟨x, mem_rootSubmodule_of_mem_weightSpace hχ hx⟩) : L) =
          -(Complex.exp (χ (X j)) • x) := by
        rw [map_neg, Submodule.coe_neg, hρ]
        exact congrArg Neg.neg (hτ j χ x hx)
      rw [hj, neg_smul]
    · refine ⟨0, weakTendsto_twistInverse_of_pos hH σ hσ hX hτ hreg C hC hχ hbot
        (hgrow χ ⟨hχ, hbot⟩ hgt) hx, fun ρ _ => ?_⟩
      simpa only [map_zero] using weakTendsto_const (l := atTop) (0 : rootSubmodule H)
  let S : Submodule ℂ (rootSubmodule H) :=
    { carrier := {z | ∃ y : rootSubmodule H, WeakTendsto (fun j => C j z) atTop y ∧
        ∀ ρ : ℕ → Module.End ℂ (rootSubmodule H),
          (∀ j (y : rootSubmodule H), (ρ j y : L) = τ j y) →
          WeakTendsto (fun j => ρ j y) atTop 0}
      add_mem' := by
        rintro z₁ z₂ ⟨y₁, h₁, h₁'⟩ ⟨y₂, h₂, h₂'⟩
        refine ⟨y₁ + y₂, ?_, fun ρ hρ => ?_⟩
        · simpa only [map_add] using h₁.add h₂
        · simpa only [map_add, add_zero] using (h₁' ρ hρ).add (h₂' ρ hρ)
      zero_mem' := ⟨0, by simpa only [map_zero] using weakTendsto_const (l := atTop) (0 : rootSubmodule H),
        fun ρ _ => by simpa only [map_zero] using weakTendsto_const (l := atTop) (0 : rootSubmodule H)⟩
      smul_mem' := by
        rintro a z ⟨y, h, h'⟩
        refine ⟨a • y, ?_, fun ρ hρ => ?_⟩
        · simpa only [map_smul] using h.smul a
        · simpa only [map_smul, smul_zero] using (h' ρ hρ).smul a }
  have hS : ∀ z : rootSubmodule H, z ∈ S := by
    have hle : rootSubmodule H ≤ S.map (rootSubmodule H).subtype := by
      show (⨆ (χ : H → ℂ) (_ : χ ≠ 0), (weightSpace L χ : Submodule ℂ L)) ≤ _
      refine iSup₂_le fun χ hχ => ?_
      by_cases hbot : weightSpace L χ = ⊥
      · rw [hbot, LieSubmodule.bot_toSubmodule]
        exact bot_le
      · intro x hx
        exact ⟨⟨x, mem_rootSubmodule_of_mem_weightSpace hχ hx⟩, hroot χ hχ hbot x hx, rfl⟩
    intro z
    obtain ⟨z', hz', hzz'⟩ := Submodule.mem_map.mp (hle z.2)
    rwa [show z' = z from Subtype.ext hzz'] at hz'
  have hall : ∀ z : rootSubmodule H, ∃ y : rootSubmodule H,
      WeakTendsto (fun j => C j z) atTop y ∧
      ∀ ρ : ℕ → Module.End ℂ (rootSubmodule H),
        (∀ j (y : rootSubmodule H), (ρ j y : L) = τ j y) →
        WeakTendsto (fun j => ρ j y) atTop 0 := hS
  choose f hf hf' using hall
  let Cinf : Module.End ℂ (rootSubmodule H) :=
    { toFun := f
      map_add' := fun z₁ z₂ =>
        (hf (z₁ + z₂)).unique (by simpa only [map_add] using (hf z₁).add (hf z₂))
      map_smul' := fun a z => (hf (a • z)).unique (by simpa only [map_smul, RingHom.id_apply] using (hf z).smul a) }
  refine ⟨Cinf, weakTendsto_of_forall_apply fun z => hf z,
    fun ρ hρ => weakTendsto_of_forall_apply fun z => ?_⟩
  show WeakTendsto (fun j => ρ j (f z)) atTop 0
  exact hf' z ρ hρ

end Limits

end Langlands.Stabilization.Local.Archimedean
