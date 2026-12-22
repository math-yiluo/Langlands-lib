import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.RingTheory.Artinian.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel

/-! # Twisted fixed points along a central series with rational layers -/

namespace Langlands

universe u v

/-- A descending series of subgroups of `H`, ending in the trivial subgroup, such that
commutators with elements of step `j` lie in step `j + 1`, together with coordinates
`coord j : H → V j` that are additive on step `j`, vanish exactly on step `j + 1` and
reach every vector of `V j` from step `j`. They identify each layer
`step j / step (j + 1)` with the additive group `V j`. -/
structure CentralSeriesCoordinates (H : Type u) [Group H] (V : ℕ → Type v)
    [∀ j, AddCommGroup (V j)] where
  /-- The steps of the series. -/
  step : ℕ → Subgroup H
  step_succ_le : ∀ j, step (j + 1) ≤ step j
  /-- A step at which the series is trivial. -/
  length : ℕ
  step_length : step length = ⊥
  commutator_mem : ∀ (j : ℕ) (x y : H), y ∈ step j → x * y * x⁻¹ * y⁻¹ ∈ step (j + 1)
  /-- The coordinate of the layer `j`. -/
  coord : ∀ j, H → V j
  coord_mul : ∀ (j : ℕ) (x y : H), x ∈ step j → y ∈ step j →
    coord j (x * y) = coord j x + coord j y
  coord_eq_zero_iff : ∀ (j : ℕ) (x : H), x ∈ step j → (coord j x = 0 ↔ x ∈ step (j + 1))
  exists_coord_eq : ∀ (j : ℕ) (v : V j), ∃ x ∈ step j, coord j x = v

namespace CentralSeriesCoordinates

variable {H : Type u} [Group H] {V : ℕ → Type v} [∀ j, AddCommGroup (V j)]
  (𝓕 : CentralSeriesCoordinates H V)

/-- The endomorphism `f` maps every step of the series into itself. -/
def Preserves (f : H →* H) : Prop :=
  ∀ (j : ℕ) (x : H), x ∈ 𝓕.step j → f x ∈ 𝓕.step j

/-- Every point `y` whose defect `y⁻¹ * β y` lies in step `j` is moved to a `β`-fixed point
by the twisted action `y ↦ (α ν)⁻¹ * y * β ν` of some `ν` in step `j`. -/
def TwistFixable (β α : H →* H) (j : ℕ) : Prop :=
  ∀ y : H, y⁻¹ * β y ∈ 𝓕.step j →
    ∃ ν ∈ 𝓕.step j, β ((α ν)⁻¹ * y * β ν) = (α ν)⁻¹ * y * β ν

theorem step_antitone : Antitone 𝓕.step :=
  antitone_nat_of_succ_le 𝓕.step_succ_le

theorem step_eq_bot {j : ℕ} (hj : 𝓕.length ≤ j) : 𝓕.step j = ⊥ := by
  have h := 𝓕.step_antitone hj
  rw [𝓕.step_length] at h
  exact le_bot_iff.1 h

theorem coord_one (j : ℕ) : 𝓕.coord j 1 = 0 := by
  have h := 𝓕.coord_mul j 1 1 (one_mem _) (one_mem _)
  rw [mul_one] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem coord_inv {j : ℕ} {x : H} (hx : x ∈ 𝓕.step j) : 𝓕.coord j x⁻¹ = -𝓕.coord j x := by
  have h := 𝓕.coord_mul j x⁻¹ x (inv_mem hx) hx
  rw [inv_mul_cancel, coord_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem coord_eq_zero_of_mem_succ {j : ℕ} {x : H} (hx : x ∈ 𝓕.step (j + 1)) :
    𝓕.coord j x = 0 :=
  (𝓕.coord_eq_zero_iff j x (𝓕.step_succ_le j hx)).2 hx

theorem conj_mem {j : ℕ} (x : H) {y : H} (hy : y ∈ 𝓕.step j) : x * y * x⁻¹ ∈ 𝓕.step j := by
  have h := 𝓕.step_succ_le j (𝓕.commutator_mem j x y hy)
  have e : x * y * x⁻¹ = x * y * x⁻¹ * y⁻¹ * y := by group
  rw [e]
  exact mul_mem h hy

/-- Elements of step `j` are central modulo step `j + 1`. -/
theorem coord_conj {j : ℕ} (x : H) {y : H} (hy : y ∈ 𝓕.step j) :
    𝓕.coord j (x * y * x⁻¹) = 𝓕.coord j y := by
  have hc := 𝓕.commutator_mem j x y hy
  have e : x * y * x⁻¹ = x * y * x⁻¹ * y⁻¹ * y := by group
  rw [e, 𝓕.coord_mul j _ _ (𝓕.step_succ_le j hc) hy, 𝓕.coord_eq_zero_of_mem_succ hc, zero_add]

theorem coord_map_eq_of_coord_eq {f : H →* H} (hf : 𝓕.Preserves f) {j : ℕ} {x x' : H}
    (hx : x ∈ 𝓕.step j) (hx' : x' ∈ 𝓕.step j) (h : 𝓕.coord j x = 𝓕.coord j x') :
    𝓕.coord j (f x) = 𝓕.coord j (f x') := by
  have hm : x'⁻¹ * x ∈ 𝓕.step j := mul_mem (inv_mem hx') hx
  have h0 : x'⁻¹ * x ∈ 𝓕.step (j + 1) := by
    rw [← 𝓕.coord_eq_zero_iff j _ hm, 𝓕.coord_mul j _ _ (inv_mem hx') hx, 𝓕.coord_inv hx', h,
      neg_add_cancel]
  have h1 := 𝓕.coord_eq_zero_of_mem_succ (hf (j + 1) _ h0)
  rw [map_mul, map_inv, 𝓕.coord_mul j _ _ (inv_mem (hf j _ hx')) (hf j _ hx),
    𝓕.coord_inv (hf j _ hx')] at h1
  exact (neg_add_eq_zero.1 h1).symm

/-- An endomorphism preserving the series induces a `ℚ`-linear map on each layer. -/
theorem exists_layerMap [∀ j, Module ℚ (V j)] {f : H →* H} (hf : 𝓕.Preserves f) (j : ℕ) :
    ∃ A : V j →ₗ[ℚ] V j, ∀ x ∈ 𝓕.step j, 𝓕.coord j (f x) = A (𝓕.coord j x) := by
  choose s hs hsq using 𝓕.exists_coord_eq j
  let g : V j →+ V j :=
    { toFun := fun v => 𝓕.coord j (f (s v))
      map_zero' := by
        show 𝓕.coord j (f (s 0)) = 0
        rw [𝓕.coord_map_eq_of_coord_eq hf (hs 0) (one_mem _)
          ((hsq 0).trans (𝓕.coord_one j).symm), map_one, 𝓕.coord_one]
      map_add' := fun v w => by
        show 𝓕.coord j (f (s (v + w))) = 𝓕.coord j (f (s v)) + 𝓕.coord j (f (s w))
        rw [𝓕.coord_map_eq_of_coord_eq hf (hs (v + w)) (mul_mem (hs v) (hs w))
            (by rw [hsq, 𝓕.coord_mul j _ _ (hs v) (hs w), hsq, hsq]),
          map_mul, 𝓕.coord_mul j _ _ (hf j _ (hs v)) (hf j _ (hs w))] }
  refine ⟨g.toRatLinearMap, fun x hx => ?_⟩
  exact 𝓕.coord_map_eq_of_coord_eq hf hx (hs _) (hsq _).symm

/-- Layer maps of commuting endomorphisms commute. -/
theorem commute_layerMap [∀ j, Module ℚ (V j)] {j : ℕ} {α β : H →* H}
    (hα : 𝓕.Preserves α) (hβ : 𝓕.Preserves β) (hαβ : ∀ x, α (β x) = β (α x))
    {A B : V j →ₗ[ℚ] V j} (hA : ∀ x ∈ 𝓕.step j, 𝓕.coord j (α x) = A (𝓕.coord j x))
    (hB : ∀ x ∈ 𝓕.step j, 𝓕.coord j (β x) = B (𝓕.coord j x)) :
    Commute A B := by
  show A * B = B * A
  refine LinearMap.ext fun v => ?_
  obtain ⟨x, hx, rfl⟩ := 𝓕.exists_coord_eq j v
  show A (B (𝓕.coord j x)) = B (A (𝓕.coord j x))
  rw [← hB x hx, ← hA _ (hβ j x hx), hαβ, ← hA x hx, ← hB _ (hα j x hx)]

/-- The defect of a twisted translate, computed on the layer `j`. -/
theorem twist_defect {β α : H →* H} (hβ : 𝓕.Preserves β) (hα : 𝓕.Preserves α) {j : ℕ}
    {y ν : H} (hy : y⁻¹ * β y ∈ 𝓕.step j) (hν : ν ∈ 𝓕.step j) :
    ((α ν)⁻¹ * y * β ν)⁻¹ * β ((α ν)⁻¹ * y * β ν) ∈ 𝓕.step j ∧
      𝓕.coord j (((α ν)⁻¹ * y * β ν)⁻¹ * β ((α ν)⁻¹ * y * β ν)) =
        𝓕.coord j (y⁻¹ * β y) + (𝓕.coord j (β (β ν)) - 𝓕.coord j (β (α ν)) -
          𝓕.coord j (β ν) + 𝓕.coord j (α ν)) := by
  have ha := hα j ν hν
  have hb := hβ j ν hν
  have hc := hβ j _ ha
  have he := hβ j _ hb
  have hac : α ν * (β (α ν))⁻¹ ∈ 𝓕.step j := mul_mem ha (inv_mem hc)
  have hk := 𝓕.conj_mem y⁻¹ hac
  have heq : ((α ν)⁻¹ * y * β ν)⁻¹ * β ((α ν)⁻¹ * y * β ν) =
      (β ν)⁻¹ * (y⁻¹ * (α ν * (β (α ν))⁻¹) * y⁻¹⁻¹) * (y⁻¹ * β y) * β (β ν) := by
    simp only [map_mul, map_inv]
    group
  rw [heq]
  have h1 := mul_mem (inv_mem hb) hk
  have h2 := mul_mem h1 hy
  refine ⟨mul_mem h2 he, ?_⟩
  rw [𝓕.coord_mul j _ _ h2 he, 𝓕.coord_mul j _ _ h1 hy, 𝓕.coord_mul j _ _ (inv_mem hb) hk,
    𝓕.coord_conj y⁻¹ hac, 𝓕.coord_mul j _ _ ha (inv_mem hc), 𝓕.coord_inv hb, 𝓕.coord_inv hc]
  abel

/-- A defect whose layer coordinate is killed by a power of `B - 1`, where `B` is the layer map
of `β`, lies in the next step. -/
theorem mem_succ_of_pow_sub_one [∀ j, Module ℚ (V j)] {β : H →* H} (hβ : 𝓕.Preserves β)
    (hfix₁ : ∀ x, β (x⁻¹ * β x) = x⁻¹ * β x → β x = x) {j : ℕ}
    (h₁ : 𝓕.TwistFixable β (MonoidHom.id H) (j + 1)) {B : V j →ₗ[ℚ] V j}
    (hB : ∀ x ∈ 𝓕.step j, 𝓕.coord j (β x) = B (𝓕.coord j x)) :
    ∀ (i : ℕ) (x : H), x⁻¹ * β x ∈ 𝓕.step j →
      ((B - 1) ^ i) (𝓕.coord j (x⁻¹ * β x)) = 0 → x⁻¹ * β x ∈ 𝓕.step (j + 1) := by
  intro i
  induction i with
  | zero =>
    intro x hx h
    rw [pow_zero, Module.End.one_apply] at h
    exact (𝓕.coord_eq_zero_iff j _ hx).1 h
  | succ i ih =>
    intro x hx h
    have hβz := hβ j _ hx
    have hzz : (x⁻¹ * β x)⁻¹ * β (x⁻¹ * β x) ∈ 𝓕.step j := mul_mem (inv_mem hx) hβz
    have hcz : 𝓕.coord j ((x⁻¹ * β x)⁻¹ * β (x⁻¹ * β x)) =
        (B - 1) (𝓕.coord j (x⁻¹ * β x)) := by
      rw [𝓕.coord_mul j _ _ (inv_mem hx) hβz, 𝓕.coord_inv hx, hB _ hx, LinearMap.sub_apply,
        Module.End.one_apply]
      abel
    have hzs : (x⁻¹ * β x)⁻¹ * β (x⁻¹ * β x) ∈ 𝓕.step (j + 1) := by
      refine ih _ hzz ?_
      rw [hcz, ← Module.End.mul_apply, ← pow_succ]
      exact h
    obtain ⟨ν, hν, hfν⟩ := h₁ _ hzs
    have hxν : β (x * ν) = x * ν := by
      apply hfix₁
      have e : (x * ν)⁻¹ * β (x * ν) = (MonoidHom.id H ν)⁻¹ * (x⁻¹ * β x) * β ν := by
        simp only [map_mul, MonoidHom.id_apply]
        group
      rw [e]
      exact hfν
    rw [map_mul] at hxν
    have e : x⁻¹ * β x = ν * (β ν)⁻¹ :=
      calc x⁻¹ * β x = x⁻¹ * (β x * β ν) * (β ν)⁻¹ := by group
        _ = x⁻¹ * (x * ν) * (β ν)⁻¹ := by rw [hxν]
        _ = ν * (β ν)⁻¹ := by group
    rw [e]
    exact mul_mem hν (inv_mem (hβ _ ν hν))

/-- Linear algebra of the inductive step: if `A` and `B` commute and every `v` with
`B v = A v` is fixed by `B`, then some power of `B - 1` kills every vector after a correction
by `(B - 1) (B - A)`. -/
theorem exists_pow_sub_one_eq_zero {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (A B : Module.End K W) (hAB : Commute A B)
    (hfix : ∀ v, B v = A v → B v = v) :
    ∃ n : ℕ, ∀ d : W, ∃ v : W, ((B - 1) ^ n) (d + (B (B v) - B (A v) - B v + A v)) = 0 := by
  obtain ⟨n, hn, hn1⟩ := ((LinearMap.eventually_isCompl_ker_pow_range_pow (B - 1)).and
    (Filter.eventually_ge_atTop 1)).exists
  refine ⟨n, fun d => ?_⟩
  set f : Module.End K W := B - 1 with hf
  have hcBA : Commute (B - A) f :=
    ((Commute.refl B).sub_left hAB).sub_right (Commute.one_right _)
  have hch : Commute (f * (B - A)) f := (Commute.refl f).mul_left hcBA
  have hfa : ∀ u, f u = B u - u := fun u => rfl
  have hmaps : ∀ g : Module.End K W, Commute g f →
      ∀ x ∈ LinearMap.range (f ^ n), g x ∈ LinearMap.range (f ^ n) := by
    intro g hg x hx
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 hx
    exact LinearMap.mem_range.2 ⟨g y, (LinearMap.congr_fun (hg.pow_right n).eq y).symm⟩
  have hker : ∀ u ∈ LinearMap.range (f ^ n), f u = 0 → u = 0 := by
    intro u hu hfu
    have hpow : f ^ n = f ^ (n - 1) * f := by rw [← pow_succ, Nat.sub_add_cancel hn1]
    have hu' : u ∈ LinearMap.ker (f ^ n) := by
      rw [LinearMap.mem_ker, hpow, Module.End.mul_apply, hfu, map_zero]
    exact (Submodule.disjoint_def.1 hn.disjoint) u hu' hu
  have hinj : Function.Injective ((f * (B - A)).restrict (hmaps _ hch)) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have hx' : f ((B - A) x.1) = 0 := congrArg Subtype.val hx
    have h1 : (B - A) x.1 = 0 := hker _ (hmaps _ hcBA _ x.2) hx'
    rw [LinearMap.sub_apply] at h1
    have h3 : f x.1 = 0 := by
      rw [hfa, hfix _ (sub_eq_zero.1 h1), sub_self]
    exact Subtype.ext (hker _ x.2 h3)
  have hsurj := LinearMap.injective_iff_surjective.1 hinj
  have hd : d ∈ LinearMap.ker (f ^ n) ⊔ LinearMap.range (f ^ n) := by
    rw [hn.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨d1, hd1, d2, hd2, rfl⟩ := Submodule.mem_sup.1 hd
  obtain ⟨w, hw⟩ := hsurj ⟨-d2, neg_mem hd2⟩
  have hw' : f ((B - A) w.1) = -d2 := congrArg Subtype.val hw
  refine ⟨w.1, ?_⟩
  have e : B (B w.1) - B (A w.1) - B w.1 + A w.1 = f ((B - A) w.1) := by
    rw [hfa]
    simp only [LinearMap.sub_apply, map_sub]
    abel
  rw [e, hw', add_neg_cancel_right]
  exact LinearMap.mem_ker.1 hd1

theorem twistFixable_of_step_eq_bot {β α : H →* H} {j : ℕ} (hj : 𝓕.step j = ⊥) :
    𝓕.TwistFixable β α j := by
  intro y hy
  refine ⟨1, one_mem _, ?_⟩
  rw [hj, Subgroup.mem_bot, inv_mul_eq_one] at hy
  simp only [map_one, inv_one, one_mul, mul_one]
  exact hy.symm

/-- The inductive step from step `j + 1` to step `j`. -/
theorem twistFixable_of_succ [∀ j, Module ℚ (V j)] [∀ j, FiniteDimensional ℚ (V j)]
    {β α : H →* H} (hβ : 𝓕.Preserves β) (hα : 𝓕.Preserves α) (hαβ : ∀ x, α (β x) = β (α x))
    (hfix : ∀ x, β ((α x)⁻¹ * β x) = (α x)⁻¹ * β x → β x = x)
    (hfix₁ : ∀ x, β (x⁻¹ * β x) = x⁻¹ * β x → β x = x) {j : ℕ}
    (hα₁ : 𝓕.TwistFixable β α (j + 1)) (h₁ : 𝓕.TwistFixable β (MonoidHom.id H) (j + 1)) :
    𝓕.TwistFixable β α j := by
  intro y hy
  obtain ⟨A, hA⟩ := 𝓕.exists_layerMap hα j
  obtain ⟨B, hB⟩ := 𝓕.exists_layerMap hβ j
  have hAB : Commute A B := 𝓕.commute_layerMap hα hβ hαβ hA hB
  have hBA : ∀ v, B v = A v → B v = v := by
    intro v hv
    obtain ⟨ν, hν, rfl⟩ := 𝓕.exists_coord_eq j v
    have hm : (α ν)⁻¹ * β ν ∈ 𝓕.step j := mul_mem (inv_mem (hα j ν hν)) (hβ j ν hν)
    have he : (α ν)⁻¹ * β ν ∈ 𝓕.step (j + 1) := by
      rw [← 𝓕.coord_eq_zero_iff j _ hm, 𝓕.coord_mul j _ _ (inv_mem (hα j ν hν)) (hβ j ν hν),
        𝓕.coord_inv (hα j ν hν), hA ν hν, hB ν hν, hv, neg_add_cancel]
    have hde : ((α ν)⁻¹ * β ν)⁻¹ * β ((α ν)⁻¹ * β ν) ∈ 𝓕.step (j + 1) :=
      mul_mem (inv_mem he) (hβ _ _ he)
    obtain ⟨ν', hν', hfν'⟩ := hα₁ _ hde
    have hfix' : β (ν * ν') = ν * ν' := by
      apply hfix
      have e : (α (ν * ν'))⁻¹ * β (ν * ν') = (α ν')⁻¹ * ((α ν)⁻¹ * β ν) * β ν' := by
        simp only [map_mul]
        group
      rw [e]
      exact hfν'
    have hν'j := 𝓕.step_succ_le j hν'
    have hq : 𝓕.coord j (ν * ν') = 𝓕.coord j ν := by
      rw [𝓕.coord_mul j _ _ hν hν'j, 𝓕.coord_eq_zero_of_mem_succ hν', add_zero]
    rw [← hq, ← hB _ (mul_mem hν hν'j), hfix']
  obtain ⟨n, hn⟩ := exists_pow_sub_one_eq_zero A B hAB hBA
  obtain ⟨v, hv⟩ := hn (𝓕.coord j (y⁻¹ * β y))
  obtain ⟨ν, hν, rfl⟩ := 𝓕.exists_coord_eq j v
  obtain ⟨hw, hqw⟩ := 𝓕.twist_defect hβ hα hy hν
  have hw' := 𝓕.mem_succ_of_pow_sub_one hβ hfix₁ h₁ hB n _ hw (by
    rw [hqw, hB _ (hβ j ν hν), hB _ (hα j ν hν), hB ν hν, hA ν hν]
    exact hv)
  obtain ⟨ν', hν', hfν'⟩ := hα₁ _ hw'
  refine ⟨ν * ν', mul_mem hν (𝓕.step_succ_le j hν'), ?_⟩
  have e : (α (ν * ν'))⁻¹ * y * β (ν * ν') = (α ν')⁻¹ * ((α ν)⁻¹ * y * β ν) * β ν' := by
    simp only [map_mul]
    group
  rw [e]
  exact hfν'

/-- Let `β` and `α` be commuting endomorphisms preserving the series, with rational
finite-dimensional layers. Suppose that `β x = x` whenever `(α x)⁻¹ * β x` is `β`-fixed, and
also whenever `x⁻¹ * β x` is `β`-fixed. Then every point whose defect `y⁻¹ * β y` lies in
step `j` is moved to a `β`-fixed point by the twisted action of an element of step `j`. -/
theorem twistFixable [∀ j, Module ℚ (V j)] [∀ j, FiniteDimensional ℚ (V j)]
    {β α : H →* H} (hβ : 𝓕.Preserves β) (hα : 𝓕.Preserves α) (hαβ : ∀ x, α (β x) = β (α x))
    (hfix : ∀ x, β ((α x)⁻¹ * β x) = (α x)⁻¹ * β x → β x = x)
    (hfix₁ : ∀ x, β (x⁻¹ * β x) = x⁻¹ * β x → β x = x) (j : ℕ) :
    𝓕.TwistFixable β α j := by
  have hid : 𝓕.Preserves (MonoidHom.id H) := fun _ _ hx => hx
  have key : ∀ m j, 𝓕.length ≤ j + m →
      𝓕.TwistFixable β α j ∧ 𝓕.TwistFixable β (MonoidHom.id H) j := by
    intro m
    induction m with
    | zero =>
      intro j hj
      exact ⟨𝓕.twistFixable_of_step_eq_bot (𝓕.step_eq_bot hj),
        𝓕.twistFixable_of_step_eq_bot (𝓕.step_eq_bot hj)⟩
    | succ m ih =>
      intro j hj
      obtain ⟨h1, h2⟩ := ih (j + 1) (by omega)
      exact ⟨𝓕.twistFixable_of_succ hβ hα hαβ hfix hfix₁ h1 h2,
        𝓕.twistFixable_of_succ hβ hid (fun _ => rfl) (fun x => hfix₁ x) hfix₁ h2 h2⟩
  exact (key 𝓕.length j (by omega)).1

end CentralSeriesCoordinates

end Langlands
