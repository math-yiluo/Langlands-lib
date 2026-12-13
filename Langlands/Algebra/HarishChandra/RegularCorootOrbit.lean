import Batteries.Tactic.OpenPrivate
import Langlands.Algebra.HarishChandra.SplitCartanWeyl
import Langlands.LinearAlgebra.RegularReflectionOrbit

/-! # Weyl orbits at real coroot-regular parameters -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Algebra.HarishChandra

open LieAlgebra LieModule
open private rootReflectionGroup_lift from Langlands.Algebra.HarishChandra.RootReflectionGroupFiniteProof

variable {L M : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
  {H : LieSubalgebra ℂ L} {K : LieSubalgebra ℂ M}

/-- The normalization in the generators of `rootReflectionGroup`. -/
def IsNormalizedCoroot (α : H →ₗ[ℂ] ℂ) (h : H) : Prop :=
  ∃ e f : L, e ∈ weightSpace L ⇑α ∧ f ∈ weightSpace L (-⇑α) ∧ ⁅e, f⁆ = (h : L) ∧ α h = 2

/-- The parameter takes real nonzero values on all normalized coroots. -/
def IsRealCorootRegular (ν : H →ₗ[ℂ] ℂ) : Prop :=
  ∀ α h, IsNormalizedCoroot α h → ∃ r : ℝ, r ≠ 0 ∧ ν h = r

theorem IsNormalizedCoroot.map {α : H →ₗ[ℂ] ℂ} {h : H} (ha : IsNormalizedCoroot α h)
    (E : L ≃ₗ⁅ℂ⁆ M) (T : H ≃ₗ[ℂ] K) (hE : ∀ y : H, E (y : L) = (T y : M)) :
    IsNormalizedCoroot (α.comp T.symm.toLinearMap) (T h) := by
  obtain ⟨e, f, he, hf, hef, hh⟩ := ha
  refine ⟨E e, E f, ?_, ?_, by rw [← E.map_lie, hef, hE], by simp [hh]⟩
  · rw [mem_weightSpace] at he ⊢
    intro y
    obtain ⟨x, rfl⟩ := T.surjective y
    change ⁅(T x : M), E e⁆ = α (T.symm (T x)) • E e
    rw [← hE, ← E.map_lie, T.symm_apply_apply, ← map_smul]
    exact congrArg E (he x)
  · rw [mem_weightSpace] at hf ⊢
    intro y
    obtain ⟨x, rfl⟩ := T.surjective y
    change ⁅(T x : M), E f⁆ = (-α (T.symm (T x))) • E f
    rw [← hE, ← E.map_lie, T.symm_apply_apply, ← map_smul]
    exact congrArg E (hf x)

theorem IsRealCorootRegular.pullback {ν : K →ₗ[ℂ] ℂ} (hν : IsRealCorootRegular ν)
    (E : L ≃ₗ⁅ℂ⁆ M) (T : H ≃ₗ[ℂ] K) (hE : ∀ y : H, E (y : L) = (T y : M))
    {μ : H →ₗ[ℂ] ℂ} (hμ : ∀ y, μ y = ν (T y)) : IsRealCorootRegular μ := by
  intro α h ha
  rw [hμ]
  exact hν _ _ (ha.map E T hE)

local notation "W" => rootReflectionGroup H
local notation "D" => (H →ₗ[ℂ] ℂ)

private def reflections (H : LieSubalgebra ℂ L) : Set (rootReflectionGroup H) :=
  {s | ∃ α h, IsNormalizedCoroot α h ∧ ∀ ν, s.val ν = ν - ν h • α}

private theorem generate : Subgroup.closure (reflections H) = ⊤ := by
  apply top_unique
  rintro ⟨s, hs⟩ htop
  clear htop
  change s ∈ Subgroup.closure _ at hs
  induction hs using Subgroup.closure_induction with
  | mem t ht =>
    apply Subgroup.subset_closure
    obtain ⟨α, h, e, f, he, hf, hef, hh, ht⟩ := ht
    exact ⟨α, h, ⟨e, f, he, hf, hef, hh⟩, ht⟩
  | one => exact one_mem _
  | mul u v _ _ hu hv => exact mul_mem hu hv
  | inv v _ hv => exact inv_mem hv

private theorem square (s : W) (hs : s ∈ reflections H) : s * s = 1 := by
  obtain ⟨α, h, ⟨_, _, _, _, _, hh⟩, hs⟩ := hs
  apply Subtype.ext
  apply LinearEquiv.ext
  intro ν
  change s.val (s.val ν) = ν
  rw [hs, hs, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hh]
  module

variable [FiniteDimensional ℂ L]

private theorem stable (hC : IsSplitCartan H) (s : W) (hs : s ∈ reflections H)
    (t : W) (ht : t ∈ reflections H) : s * t * s ∈ reflections H := by
  let : IsLieAbelian H := hC.isLieAbelian
  obtain ⟨E, T, hE, hT, _⟩ := rootReflectionGroup_lift s
  obtain ⟨α, h, ha, ht⟩ := ht
  have hsq (ν : D) : s.val (s.val ν) = ν := by
    change (s * s).val ν = ν
    rw [square s hs]
    rfl
  have he : α.comp T.symm.toLinearMap = s.val α := by
    ext y
    obtain ⟨x, rfl⟩ := T.surjective y
    change α (T.symm (T x)) = s.val α (T x)
    rw [T.symm_apply_apply, ← hT, hsq]
  refine ⟨_, _, ha.map E T hE, ?_⟩
  intro ν
  change s.val (t.val (s.val ν)) = _
  rw [ht, map_sub, map_smul, hsq, hT, he]

theorem IsRealCorootRegular.weyl {ν : D} (hν : IsRealCorootRegular ν)
    (hC : IsSplitCartan H) (w : W) : IsRealCorootRegular (w.val ν) := by
  let : IsLieAbelian H := hC.isLieAbelian
  obtain ⟨E, T, hE, hT, _⟩ := rootReflectionGroup_lift w
  exact hν.pullback E T hE (hT ν)

theorem IsRealCorootRegular.injective {ν : D} (hν : IsRealCorootRegular ν)
    (hC : IsSplitCartan H) : Function.Injective fun w : W => w.val ν := by
  let : Finite W := hC.finite_rootReflectionGroup
  apply RegularReflectionOrbit.injective (S := reflections H)
  refine ⟨generate, square, stable hC, ?_, ?_, ?_⟩
  · rintro t ⟨α, h, ha, ht⟩
    obtain ⟨r, hr, he⟩ := hν α h ha
    obtain ⟨_, _, _, _, _, hh⟩ := ha
    have hα : α ≠ 0 := by intro he'; simp [he'] at hh
    rw [ht, sub_right_comm, sub_self, zero_sub, he]
    exact neg_ne_zero.mpr (smul_ne_zero (by exact_mod_cast hr : (r : ℂ) ≠ 0) hα)
  · rintro t ⟨α, h, ha, ht⟩ y
    obtain ⟨r, hr, he⟩ := hν α h ha
    refine ⟨y h / (r : ℂ), ?_⟩
    rw [ht, ht, he, sub_right_comm, sub_self, zero_sub, sub_right_comm ν, sub_self,
      zero_sub, smul_neg, smul_smul, div_mul_cancel₀ _ (by exact_mod_cast hr)]
  · rintro t ⟨α, h, ha, ht⟩ w
    obtain ⟨r, hr, he⟩ := hν α h ha
    obtain ⟨z, _, hz⟩ := hν.weyl hC w α h ha
    refine ⟨z / r, ?_⟩
    rw [ht, ht, he, hz, sub_right_comm, sub_self, zero_sub, sub_right_comm ν, sub_self,
      zero_sub, ← Complex.coe_smul, Complex.ofReal_div, smul_neg, smul_smul,
      div_mul_cancel₀ _ (by exact_mod_cast hr)]

end Langlands.Algebra.HarishChandra
