import Langlands.Representation.RealReductive.IdentityComponentCartanConjugation
import Langlands.Representation.RealReductive.IdentityComponentCompactCartanFormula

/-! # Cartan parameters under ambient conjugation -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] connectedComponentNormal

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "H" => Subgroup.connectedComponentOfOne G
local notation "S" => R.identityComponent

/-- Conjugation by an element of `G` as a continuous automorphism of `G⁰`. -/
def identityComponentConj (a : G) : H ≃ₜ* H where
  toMulEquiv := MulAut.conjNormal a
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    change Continuous (fun x : H => a * (x : G) * a⁻¹)
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    change Continuous (fun x : H => ((MulAut.conjNormal a).symm x : G))
    simp only [MulAut.conjNormal_symm_apply]
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const

theorem identityComponentAdjoint_conjugate_apply (a : G) (g : H) (X : (S).lieAlgebra) :
    (S).adjoint (identityComponentConj a g) (R.identityComponentAdjoint a X) =
      R.identityComponentAdjoint a ((S).adjoint g X) := by
  let d := R.lieEquivToIdentityComponent
  apply d.symm.injective
  change R.adjoint ((MulAut.conjNormal a g : H) : G) (d.symm (d (R.adjoint a (d.symm X)))) =
    d.symm (d (R.adjoint a (d.symm ((S).adjoint g X))))
  rw [d.symm_apply_apply, d.symm_apply_apply, MulAut.conjNormal_apply]
  exact R.adjoint_conjugate_apply a (g : G) (d.symm X)

theorem identityComponentComplexAdjoint_conjugate_apply (a : G) (g : H)
    (Y : (S).complexLieAlgebra) :
    (S).complexAdjoint (identityComponentConj a g) (R.identityComponentComplexAdjoint a Y) =
      R.identityComponentComplexAdjoint a ((S).complexAdjoint g Y) := by
  induction Y using TensorProduct.inductionOn with
  | tmul z X =>
    simp only [R.identityComponentComplexAdjoint_tmul, complexAdjoint_tmul,
      R.identityComponentAdjoint_conjugate_apply]
  | add X Y hX hY => simp only [map_add, hX, hY]

theorem identityComponentConj_mem_compactCartanSubgroup_iff (a : G)
    (𝔱 : LieSubalgebra ℝ (S).lieAlgebra) (g : H) :
    identityComponentConj a g ∈ (S).compactCartanSubgroup (R.identityComponentConjCartan a 𝔱) ↔
      g ∈ (S).compactCartanSubgroup 𝔱 := by
  let cartanEquiv := R.identityComponentCartanConjEquiv a 𝔱
  rw [mem_compactCartanSubgroup, mem_compactCartanSubgroup]
  constructor
  · intro hm
    refine ⟨mem_connectedComponentOfOne_identityComponent g, fun X hX => ?_⟩
    have h := hm.2 (cartanEquiv ⟨X, hX⟩) (cartanEquiv ⟨X, hX⟩).property
    change (S).adjoint (identityComponentConj a g) (R.identityComponentAdjoint a X) =
      R.identityComponentAdjoint a X at h
    rw [R.identityComponentAdjoint_conjugate_apply] at h
    exact (R.identityComponentAdjoint a).injective h
  · intro hm
    refine ⟨mem_connectedComponentOfOne_identityComponent _, fun X hX => ?_⟩
    obtain ⟨Y, he⟩ := cartanEquiv.surjective ⟨X, hX⟩
    have hY : R.identityComponentAdjoint a Y = X := congrArg Subtype.val he
    rw [← hY, R.identityComponentAdjoint_conjugate_apply, hm.2 Y Y.property]

/-- Ambient conjugation maps the compact Cartan subgroup to that of the conjugate Cartan. -/
def identityComponentCompactCartanConjEquiv (a : G) (𝔱 : LieSubalgebra ℝ (S).lieAlgebra) :
    (S).compactCartanSubgroup 𝔱 ≃ₜ* (S).compactCartanSubgroup (R.identityComponentConjCartan a 𝔱) :=
  Langlands.QuotientIntegration.subgroupContinuousMulEquiv (identityComponentConj a) _ _
    (R.identityComponentConj_mem_compactCartanSubgroup_iff a 𝔱)

theorem isCharacterDifferential_identityComponentCartanConjForms (a : G)
    (𝔱 : LieSubalgebra ℝ (S).lieAlgebra)
    {ξ : (S).compactCartanSubgroup 𝔱 →* ℂˣ} {ν : 𝔱 →ₗ[ℝ] ℂ}
    (hξ : (S).IsCharacterDifferential 𝔱 ξ ν) :
    (S).IsCharacterDifferential (R.identityComponentConjCartan a 𝔱)
      (ξ.comp (R.identityComponentCompactCartanConjEquiv a 𝔱).symm.toMonoidHom)
      (R.identityComponentCartanConjForms a 𝔱 ν) := by
  let e := R.identityComponentCartanConjEquiv a 𝔱
  let eB := R.identityComponentCompactCartanConjEquiv a 𝔱
  intro X b hb
  obtain ⟨Y, rfl⟩ := e.surjective X
  obtain ⟨c, rfl⟩ := eB.surjective b
  change identityComponentConj a (c : H) = (S).exp (R.identityComponentAdjoint a Y) at hb
  rw [R.exp_identityComponentAdjoint] at hb
  have hc : (c : H) = (S).exp (Y : (S).lieAlgebra) := (identityComponentConj a).injective hb
  change ((ξ (eB.symm (eB c)) : ℂˣ) : ℂ) =
    Complex.exp (R.identityComponentCartanConjForms a 𝔱 ν (e Y))
  rw [eB.symm_apply_apply, R.identityComponentCartanConjForms_apply]
  exact hξ Y c hc

theorem isAnalyticallyIntegral_identityComponentCartanConjForms (a : G)
    (𝔱 : LieSubalgebra ℝ (S).lieAlgebra) {ν : 𝔱 →ₗ[ℝ] ℂ}
    (hν : (S).IsAnalyticallyIntegral 𝔱 ν) :
    (S).IsAnalyticallyIntegral (R.identityComponentConjCartan a 𝔱)
      (R.identityComponentCartanConjForms a 𝔱 ν) := by
  obtain ⟨ξ, hc, hξ⟩ := hν
  let eB := R.identityComponentCompactCartanConjEquiv a 𝔱
  exact ⟨ξ.comp eB.symm.toMonoidHom, hc.comp eB.symm.continuous,
    R.isCharacterDifferential_identityComponentCartanConjForms a 𝔱 hξ⟩

theorem isPositiveSystem_identityComponentCartanConjForms (a : G)
    (𝔱 : LieSubalgebra ℝ (S).lieAlgebra) {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
    (hΔ : (S).IsPositiveSystem 𝔱 Δ) :
    (S).IsPositiveSystem (R.identityComponentConjCartan a 𝔱)
      (R.identityComponentCartanConjForms a 𝔱 '' Δ) := by
  let e := R.identityComponentCartanConjEquiv a 𝔱
  let F := R.identityComponentCartanConjForms a 𝔱
  obtain ⟨X, hX, rfl⟩ := hΔ
  refine ⟨e X, ?_, ?_⟩
  · intro β hβ
    obtain ⟨α, rfl⟩ := F.surjective β
    rw [R.identityComponentCartanConjForms_apply]
    exact hX α ((R.isRoot_identityComponentCartanConjForms_iff a 𝔱 α).mp hβ)
  · ext β
    obtain ⟨α, rfl⟩ := F.surjective β
    change (∃ γ ∈ _, F γ = F α) ↔
      (S).IsRoot (R.identityComponentConjCartan a 𝔱) (F α) ∧ 0 < (F α (e X)).im
    rw [R.isRoot_identityComponentCartanConjForms_iff, R.identityComponentCartanConjForms_apply]
    exact ⟨fun ⟨γ, hγ, he⟩ => F.injective he ▸ hγ, fun hα => ⟨α, hα, rfl⟩⟩

theorem rho_identityComponentCartanConjForms (a : G)
    (𝔱 : LieSubalgebra ℝ (S).lieAlgebra) (Δ : Set (𝔱 →ₗ[ℝ] ℂ)) :
    rho (R.identityComponentCartanConjForms a 𝔱 '' Δ) =
      R.identityComponentCartanConjForms a 𝔱 (rho Δ) := by
  let e := R.identityComponentCartanConjEquiv a 𝔱
  exact rho_image_comp_of_surjective e.symm.toLinearEquiv.toLinearMap e.symm.surjective Δ

theorem isDominant_identityComponentCartanConjForms (a : G)
    (𝔱 : LieSubalgebra ℝ (S).lieAlgebra) (ha : a ∈ R.maximalCompact)
    (ht : (S).IsCompactCartan 𝔱) {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {lam : 𝔱 →ₗ[ℝ] ℂ}
    (hDom : (S).IsDominant 𝔱 Δ lam) :
    (S).IsDominant (R.identityComponentConjCartan a 𝔱)
      (R.identityComponentCartanConjForms a 𝔱 '' Δ) (R.identityComponentCartanConjForms a 𝔱 lam) := by
  rintro _ ⟨α, hα, rfl⟩
  rw [R.rootPairing_identityComponentCartanConjForms a 𝔱 ha ht]
  exact hDom α hα

theorem isRegularParameter_identityComponentCartanConjForms (a : G)
    (𝔱 : LieSubalgebra ℝ (S).lieAlgebra) (ha : a ∈ R.maximalCompact)
    (ht : (S).IsCompactCartan 𝔱) {lam : 𝔱 →ₗ[ℝ] ℂ} (hReg : (S).IsRegularParameter 𝔱 lam) :
    (S).IsRegularParameter (R.identityComponentConjCartan a 𝔱)
      (R.identityComponentCartanConjForms a 𝔱 lam) := by
  intro β hβ
  obtain ⟨α, rfl⟩ := (R.identityComponentCartanConjForms a 𝔱).surjective β
  rw [R.rootPairing_identityComponentCartanConjForms a 𝔱 ha ht]
  exact hReg α ((R.isRoot_identityComponentCartanConjForms_iff a 𝔱 α).mp hβ)

theorem isHarishChandraParameter_identityComponentCartanConjForms (a : G)
    (𝔱 : LieSubalgebra ℝ (S).lieAlgebra) (ha : a ∈ R.maximalCompact)
    (ht : (S).IsCompactCartan 𝔱) {lam : 𝔱 →ₗ[ℝ] ℂ} (hLam : (S).IsHarishChandraParameter 𝔱 lam) :
    (S).IsHarishChandraParameter (R.identityComponentConjCartan a 𝔱)
      (R.identityComponentCartanConjForms a 𝔱 lam) := by
  obtain ⟨Δ, hΔ, hDom, hInt⟩ := hLam
  refine ⟨R.identityComponentCartanConjForms a 𝔱 '' Δ,
    R.isPositiveSystem_identityComponentCartanConjForms a 𝔱 hΔ,
    R.isDominant_identityComponentCartanConjForms a 𝔱 ha ht hDom, ?_⟩
  rw [R.rho_identityComponentCartanConjForms, ← map_sub]
  exact R.isAnalyticallyIntegral_identityComponentCartanConjForms a 𝔱 hInt

theorem isNondegenerateParameter_identityComponentCartanConjForms (a : G)
    (𝔱 : LieSubalgebra ℝ (S).lieAlgebra) (ha : a ∈ R.maximalCompact)
    (ht : (S).IsCompactCartan 𝔱) {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {lam : 𝔱 →ₗ[ℝ] ℂ}
    (hND : (S).IsNondegenerateParameter 𝔱 lam Δ) :
    (S).IsNondegenerateParameter (R.identityComponentConjCartan a 𝔱)
      (R.identityComponentCartanConjForms a 𝔱 lam) (R.identityComponentCartanConjForms a 𝔱 '' Δ) := by
  let F := R.identityComponentCartanConjForms a 𝔱
  intro β hβ hCompact
  obtain ⟨α, rfl⟩ := F.surjective β
  rw [R.rootPairing_identityComponentCartanConjForms a 𝔱 ha ht]
  apply hND α ?_ ((R.isCompactRoot_identityComponentCartanConjForms_iff a 𝔱 ha α).mp hCompact)
  obtain ⟨⟨γ, hγ, he⟩, hSimple⟩ := hβ
  refine ⟨F.injective he ▸ hγ, fun γ hγ δ hδ hsum => ?_⟩
  exact hSimple (F γ) ⟨γ, hγ, rfl⟩ (F δ) ⟨δ, hδ, rfl⟩ (by rw [hsum, map_add])

theorem positiveRootsOfForm_identityComponentCartanConjForms (a : G)
    (𝔱 : LieSubalgebra ℝ (S).lieAlgebra) (ha : a ∈ R.maximalCompact)
    (ht : (S).IsCompactCartan 𝔱) (lam : 𝔱 →ₗ[ℝ] ℂ) :
    (S).positiveRootsOfForm (R.identityComponentConjCartan a 𝔱)
        (R.identityComponentCartanConjForms a 𝔱 lam) =
      R.identityComponentCartanConjForms a 𝔱 '' (S).positiveRootsOfForm 𝔱 lam := by
  let T := R.identityComponentConjCartan a 𝔱
  let F := R.identityComponentCartanConjForms a 𝔱
  ext β
  obtain ⟨α, rfl⟩ := F.surjective β
  change ((S).IsRoot T (F α) ∧ 0 < (S).rootPairing T (F lam) (F α)) ↔
    ∃ γ ∈ (S).positiveRootsOfForm 𝔱 lam, F γ = F α
  rw [R.isRoot_identityComponentCartanConjForms_iff,
    R.rootPairing_identityComponentCartanConjForms a 𝔱 ha ht]
  exact ⟨fun hα => ⟨α, hα, rfl⟩, fun ⟨γ, hγ, he⟩ => F.injective he ▸ hγ⟩

end Langlands.RealReductive.RealReductiveGroup
