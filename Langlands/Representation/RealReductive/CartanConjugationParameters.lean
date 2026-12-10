import Langlands.Representation.RealReductive.CartanRootTransport
import Langlands.Representation.RealReductive.DiscreteSeriesLowestKTypeTransport
import Langlands.Representation.RealReductive.SmoothVectorsLie
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Algebra.RegularTrace

/-! # Transport of compact Cartan parameters by conjugation -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct
open Langlands.LinearLieGroup

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)
  {𝔱 𝔱' : LieSubalgebra ℝ R.lieAlgebra} {k : G}
  (h : R.conjSubalgebra k 𝔱 = 𝔱')

theorem adjoint_conjugate_apply (k g : G) (X : R.lieAlgebra) :
    R.adjoint (k * g * k⁻¹) (R.adjoint k X) = R.adjoint k (R.adjoint g X) := by
  simp only [map_mul, LinearEquiv.mul_apply, R.adjoint_inv_adjoint]

/-- The adjoint action identifies a Cartan Lie algebra with its conjugate. -/
def cartanConjLieEquiv : 𝔱 ≃ₗ⁅ℝ⁆ 𝔱' :=
  (𝔱.equivMapOfInjective (R.adjointLie k).toLieHom (R.adjointLie k).injective).trans
    (LieEquiv.ofEq (R.conjSubalgebra k 𝔱) 𝔱'
      (congrArg (fun s : LieSubalgebra ℝ R.lieAlgebra => (s : Set R.lieAlgebra)) h))

@[simp] theorem coe_cartanConjLieEquiv (X : 𝔱) :
    (R.cartanConjLieEquiv h X : R.lieAlgebra) = R.adjoint k X := by
  subst 𝔱'
  rfl

@[simp] theorem coe_cartanConjLieEquiv_symm (X : 𝔱') :
    ((R.cartanConjLieEquiv h).symm X : R.lieAlgebra) = R.adjoint k⁻¹ X := by
  obtain ⟨Y, rfl⟩ := (R.cartanConjLieEquiv h).surjective X
  change ((R.cartanConjLieEquiv h).symm (R.cartanConjLieEquiv h Y) : R.lieAlgebra) =
    R.adjoint k⁻¹ (R.cartanConjLieEquiv h Y : R.lieAlgebra)
  rw [LieEquiv.symm_apply_apply, coe_cartanConjLieEquiv, adjoint_inv_adjoint]

/-- A form on the conjugate Cartan evaluates at `Ad(k) X` as the original form at `X`. -/
def cartanConjForms : (𝔱 →ₗ[ℝ] ℂ) ≃ₗ[ℝ] (𝔱' →ₗ[ℝ] ℂ) :=
  (R.cartanConjLieEquiv h).toLinearEquiv.arrowCongr (LinearEquiv.refl ℝ ℂ)

theorem cartanConjForms_apply (α : 𝔱 →ₗ[ℝ] ℂ) (X : 𝔱') :
    R.cartanConjForms h α X = α ((R.cartanConjLieEquiv h).symm X) :=
  rfl

@[simp] theorem cartanConjForms_apply_cartanConjLieEquiv (α : 𝔱 →ₗ[ℝ] ℂ) (X : 𝔱) :
    R.cartanConjForms h α (R.cartanConjLieEquiv h X) = α X := by
  rw [cartanConjForms_apply, LieEquiv.symm_apply_apply]

local notation "E" => R.cartanConjLieEquiv h
local notation "F" => R.cartanConjForms h

theorem complexAdjoint_mem_rootSpace_conj_iff (α : 𝔱 →ₗ[ℝ] ℂ) (Y : R.complexLieAlgebra) :
    R.complexAdjoint k Y ∈ R.rootSpace 𝔱' (F α) ↔ Y ∈ R.rootSpace 𝔱 α := by
  rw [mem_rootSpace, mem_rootSpace]
  have hbr (X : 𝔱) :
      ⁅(1 : ℂ) ⊗ₜ[ℝ] (E X : R.lieAlgebra), R.complexAdjoint k Y⁆ =
        R.complexAdjoint k ⁅(1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra), Y⁆ := by
    rw [LieEquiv.map_lie, complexAdjoint_tmul, coe_cartanConjLieEquiv]
  constructor
  · intro hm X
    apply (R.complexAdjoint k).injective
    change R.complexAdjoint k _ = R.complexAdjoint k (α X • Y)
    rw [map_smul, ← hbr]
    simpa only [cartanConjForms_apply_cartanConjLieEquiv] using hm (E X)
  · intro hm X
    obtain ⟨X, rfl⟩ := (E).surjective X
    change ⁅(1 : ℂ) ⊗ₜ[ℝ] (E X : R.lieAlgebra), R.complexAdjoint k Y⁆ =
      F α (E X) • R.complexAdjoint k Y
    rw [hbr, hm X, map_smul, cartanConjForms_apply_cartanConjLieEquiv]

theorem isRoot_cartanConjForms_iff (α : 𝔱 →ₗ[ℝ] ℂ) :
    R.IsRoot 𝔱' (F α) ↔ R.IsRoot 𝔱 α := by
  have hne : F α ≠ 0 ↔ α ≠ 0 := by
    rw [← map_zero F, (F).injective.ne_iff]
  unfold IsRoot
  rw [hne]
  apply and_congr_right
  intro _
  simp only [Submodule.ne_bot_iff]
  constructor
  · rintro ⟨Y, hY, hn⟩
    obtain ⟨Z, rfl⟩ := (R.complexAdjoint k).surjective Y
    exact ⟨Z, (R.complexAdjoint_mem_rootSpace_conj_iff h α Z).mp hY,
      fun hz => hn (by rw [hz, map_zero])⟩
  · rintro ⟨Y, hY, hn⟩
    exact ⟨R.complexAdjoint k Y, (R.complexAdjoint_mem_rootSpace_conj_iff h α Y).mpr hY,
      fun hz => hn ((R.complexAdjoint k).injective (hz.trans (map_zero _).symm))⟩

theorem isPositiveSystem_cartanConjForms {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
    (hΔ : R.IsPositiveSystem 𝔱 Δ) : R.IsPositiveSystem 𝔱' (F '' Δ) := by
  obtain ⟨X, hX, rfl⟩ := hΔ
  refine ⟨E X, ?_, ?_⟩
  · intro β hβ
    obtain ⟨α, rfl⟩ := (F).surjective β
    rw [cartanConjForms_apply_cartanConjLieEquiv]
    exact hX α ((R.isRoot_cartanConjForms_iff h α).mp hβ)
  · ext β
    obtain ⟨α, rfl⟩ := (F).surjective β
    change (∃ a ∈ _, F a = F α) ↔ R.IsRoot 𝔱' (F α) ∧ 0 < (F α (E X)).im
    simp only [(F).injective.eq_iff]
    rw [R.isRoot_cartanConjForms_iff h, cartanConjForms_apply_cartanConjLieEquiv]
    exact ⟨fun ⟨a, ha, he⟩ => he ▸ ha, fun ha => ⟨α, ha, rfl⟩⟩

theorem rho_cartanConjForms (Δ : Set (𝔱 →ₗ[ℝ] ℂ)) : rho (F '' Δ) = F (rho Δ) :=
  rho_image_comp_of_surjective (E).symm.toLinearEquiv.toLinearMap (E).symm.surjective Δ

theorem traceForm_adjoint (a : G) (X Y : R.lieAlgebra) :
    traceForm (R.adjoint a X : A) (R.adjoint a Y : A) = traceForm (X : A) (Y : A) := by
  let b := R.toUnits a
  change Langlands.Algebra.regularTrace ℝ A ((↑b * (X : A) * ↑b⁻¹) * (↑b * (Y : A) * ↑b⁻¹)) =
    Langlands.Algebra.regularTrace ℝ A ((X : A) * (Y : A))
  simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [Langlands.Algebra.regularTrace_mul_comm ℝ A (↑b : A)]
  simp only [mul_assoc, Units.inv_mul, mul_one]

private theorem corootVector_unique_of_le_realKAlgebra (h𝔱 : 𝔱 ≤ R.realKAlgebra)
    {α : 𝔱 →ₗ[ℝ] ℂ} {X Y : 𝔱} (hX : R.IsCorootVector 𝔱 α X)
    (hY : R.IsCorootVector 𝔱 α Y) : X = Y := by
  by_contra hne
  let Z := X - Y
  have hZ : (Z : A) ≠ 0 := by
    intro hz
    exact hne (sub_eq_zero.mp (Subtype.ext (Subtype.ext hz)))
  have hdagger := R.mem_realKAlgebra.mp (h𝔱 Z.property)
  have hpos := R.dagger_isPositive (Z : A) hZ
  rw [hdagger, neg_mul, ← Langlands.Algebra.regularTrace_apply, map_neg] at hpos
  have he : traceForm (Z : A) (Z : A) = 0 := by
    change Langlands.Algebra.regularTrace ℝ A (((X : A) - (Y : A)) * (Z : A)) = 0
    rw [sub_mul, map_sub, sub_eq_zero]
    exact neg_injective ((hX Z).trans (hY Z).symm)
  exact hpos.ne' (neg_eq_zero.mpr he)

theorem isCorootVector_cartanConj_iff (α : 𝔱 →ₗ[ℝ] ℂ) (X : 𝔱) :
    R.IsCorootVector 𝔱' (F α) (E X) ↔ R.IsCorootVector 𝔱 α X := by
  constructor
  · intro hm Y
    simpa only [coe_cartanConjLieEquiv, traceForm_adjoint,
      cartanConjForms_apply_cartanConjLieEquiv] using hm (E Y)
  · intro hm Y
    obtain ⟨Y, rfl⟩ := (E).surjective Y
    change -traceForm ((E X : R.lieAlgebra) : A) ((E Y : R.lieAlgebra) : A) = (F α (E Y)).im
    simpa only [coe_cartanConjLieEquiv, traceForm_adjoint,
      cartanConjForms_apply_cartanConjLieEquiv] using hm Y

theorem corootVector_cartanConjForms (h𝔱' : 𝔱' ≤ R.realKAlgebra) (α : 𝔱 →ₗ[ℝ] ℂ) :
    R.corootVector 𝔱' (F α) = E (R.corootVector 𝔱 α) := by
  classical
  by_cases he : ∃ X, R.IsCorootVector 𝔱 α X
  · have hm := (R.isCorootVector_cartanConj_iff h α _).mpr (R.isCorootVector_corootVector 𝔱 he)
    exact R.corootVector_unique_of_le_realKAlgebra h𝔱'
      (R.isCorootVector_corootVector 𝔱' ⟨_, hm⟩) hm
  · have he' : ¬∃ X, R.IsCorootVector 𝔱' (F α) X := by
      rintro ⟨X, hX⟩
      obtain ⟨X, rfl⟩ := (E).surjective X
      exact he ⟨X, (R.isCorootVector_cartanConj_iff h α X).mp hX⟩
    simp only [corootVector, dite_eq_right he, dite_eq_right he', map_zero]

theorem rootPairing_cartanConjForms (h𝔱' : 𝔱' ≤ R.realKAlgebra) (lam α : 𝔱 →ₗ[ℝ] ℂ) :
    R.rootPairing 𝔱' (F lam) (F α) = R.rootPairing 𝔱 lam α := by
  simp only [rootPairing, R.corootVector_cartanConjForms h h𝔱',
    cartanConjForms_apply_cartanConjLieEquiv]

theorem isDominant_cartanConjForms (h𝔱' : 𝔱' ≤ R.realKAlgebra)
    {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {lam : 𝔱 →ₗ[ℝ] ℂ} (hlam : R.IsDominant 𝔱 Δ lam) :
    R.IsDominant 𝔱' (F '' Δ) (F lam) := by
  rintro _ ⟨α, hα, rfl⟩
  rw [R.rootPairing_cartanConjForms h h𝔱']
  exact hlam α hα

theorem isRegularParameter_cartanConjForms (h𝔱' : 𝔱' ≤ R.realKAlgebra)
    {lam : 𝔱 →ₗ[ℝ] ℂ} (hlam : R.IsRegularParameter 𝔱 lam) :
    R.IsRegularParameter 𝔱' (F lam) := by
  intro β hβ
  obtain ⟨α, rfl⟩ := (F).surjective β
  rw [R.rootPairing_cartanConjForms h h𝔱']
  exact hlam α ((R.isRoot_cartanConjForms_iff h α).mp hβ)

theorem positiveRootsOfForm_cartanConjForms (h𝔱' : 𝔱' ≤ R.realKAlgebra) (lam : 𝔱 →ₗ[ℝ] ℂ) :
    R.positiveRootsOfForm 𝔱' (F lam) = F '' R.positiveRootsOfForm 𝔱 lam := by
  ext β
  obtain ⟨α, rfl⟩ := (F).surjective β
  change (R.IsRoot 𝔱' (F α) ∧ 0 < R.rootPairing 𝔱' (F lam) (F α)) ↔
    ∃ a ∈ R.positiveRootsOfForm 𝔱 lam, F a = F α
  simp only [R.isRoot_cartanConjForms_iff h, R.rootPairing_cartanConjForms h h𝔱',
    (F).injective.eq_iff]
  exact ⟨fun ha => ⟨α, ha, rfl⟩, fun ⟨a, ha, e⟩ => e ▸ ha⟩

theorem mem_connectedComponentOfOne_conj_iff (a b : G) :
    a * b * a⁻¹ ∈ Subgroup.connectedComponentOfOne G ↔
      b ∈ Subgroup.connectedComponentOfOne G := by
  have hconn (a b : G) (hb : b ∈ Subgroup.connectedComponentOfOne G) :
      a * b * a⁻¹ ∈ Subgroup.connectedComponentOfOne G := by
    have hc : Continuous (fun x : G => a * x * a⁻¹) :=
      (continuous_const.mul continuous_id).mul continuous_const
    have hb' := hc.mapsTo_connectedComponent (1 : G) hb
    change a * b * a⁻¹ ∈ connectedComponent (1 : G)
    simpa only [mul_one, mul_inv_cancel] using hb'
  refine ⟨fun hb => ?_, hconn a b⟩
  have hback := hconn a⁻¹ _ hb
  simpa only [inv_inv, ← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right]
    using hback

include h in
theorem mem_compactCartanSubgroup_conj_iff (g : G) :
    k * g * k⁻¹ ∈ R.compactCartanSubgroup 𝔱' ↔ g ∈ R.compactCartanSubgroup 𝔱 := by
  rw [R.mem_compactCartanSubgroup, R.mem_compactCartanSubgroup, mem_connectedComponentOfOne_conj_iff]
  constructor
  · rintro ⟨hg, hfix⟩
    refine ⟨hg, fun X hX => ?_⟩
    have hx := hfix (E ⟨X, hX⟩) (E ⟨X, hX⟩).property
    rw [coe_cartanConjLieEquiv, R.adjoint_conjugate_apply] at hx
    exact (R.adjoint k).injective hx
  · rintro ⟨hg, hfix⟩
    refine ⟨hg, fun X hX => ?_⟩
    obtain ⟨Y, hY⟩ := (E).surjective ⟨X, hX⟩
    have he := congrArg (fun Z : 𝔱' => (Z : R.lieAlgebra)) hY
    change (E Y : R.lieAlgebra) = X at he
    rw [coe_cartanConjLieEquiv] at he
    rw [← he, R.adjoint_conjugate_apply, hfix Y Y.property]

/-- Conjugation identifies the compact Cartan subgroups of the two Cartan Lie algebras. -/
def compactCartanConjEquiv : R.compactCartanSubgroup 𝔱 ≃ₜ* R.compactCartanSubgroup 𝔱' :=
  Langlands.QuotientIntegration.subgroupContinuousMulEquiv
    { MulAut.conj k with
      continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
      continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
    _ _ (R.mem_compactCartanSubgroup_conj_iff h)

@[simp] theorem coe_compactCartanConjEquiv (b : R.compactCartanSubgroup 𝔱) :
    (R.compactCartanConjEquiv h b : G) = k * (b : G) * k⁻¹ :=
  rfl

@[simp] theorem coe_compactCartanConjEquiv_symm (b : R.compactCartanSubgroup 𝔱') :
    ((R.compactCartanConjEquiv h).symm b : G) = k⁻¹ * (b : G) * k :=
  rfl

theorem isCharacterDifferential_cartanConjForms
    {ξ : R.compactCartanSubgroup 𝔱 →* ℂˣ} {ν : 𝔱 →ₗ[ℝ] ℂ}
    (hξ : R.IsCharacterDifferential 𝔱 ξ ν) :
    R.IsCharacterDifferential 𝔱' (ξ.comp (R.compactCartanConjEquiv h).symm.toMonoidHom) (F ν) := by
  intro X b hb
  apply hξ ((E).symm X) ((R.compactCartanConjEquiv h).symm b)
  rw [coe_compactCartanConjEquiv_symm, coe_cartanConjLieEquiv_symm, R.exp_adjoint_apply,
    hb, inv_inv]

theorem isAnalyticallyIntegral_cartanConjForms {ν : 𝔱 →ₗ[ℝ] ℂ}
    (hν : R.IsAnalyticallyIntegral 𝔱 ν) : R.IsAnalyticallyIntegral 𝔱' (F ν) := by
  obtain ⟨ξ, hc, hξ⟩ := hν
  exact ⟨ξ.comp (R.compactCartanConjEquiv h).symm.toMonoidHom,
    hc.comp (R.compactCartanConjEquiv h).symm.continuous,
    R.isCharacterDifferential_cartanConjForms h hξ⟩

theorem isHarishChandraParameter_cartanConjForms (h𝔱' : 𝔱' ≤ R.realKAlgebra)
    {lam : 𝔱 →ₗ[ℝ] ℂ} (hlam : R.IsHarishChandraParameter 𝔱 lam) :
    R.IsHarishChandraParameter 𝔱' (F lam) := by
  obtain ⟨Δ, hΔ, hdom, hint⟩ := hlam
  refine ⟨F '' Δ, R.isPositiveSystem_cartanConjForms h hΔ,
    R.isDominant_cartanConjForms h h𝔱' hdom, ?_⟩
  rw [R.rho_cartanConjForms h, ← map_sub]
  exact R.isAnalyticallyIntegral_cartanConjForms h hint

end Langlands.RealReductive.RealReductiveGroup
