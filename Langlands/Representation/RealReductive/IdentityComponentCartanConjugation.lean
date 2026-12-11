import Langlands.Representation.RealReductive.IdentityComponentHarishChandraConjugation
import Langlands.Representation.RealReductive.Bridge.BasicDataInfinitesimalCharacterExistence
import Langlands.Representation.RealReductive.CartanConjugationParameters
import Langlands.Representation.RealReductive.CartanCorootZeroLieAlgebra
import Langlands.Representation.RealReductive.ParabolicCompactLevi

/-! # Compact Cartan subalgebras under ambient conjugation -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "S" => R.identityComponent

theorem coe_identityComponentAdjoint (a : G) (X : (S).lieAlgebra) :
    (R.identityComponentAdjoint a X : A) = R.ad a (X : A) := by
  let e := R.lieEquivToIdentityComponent
  change (e (R.adjoint a (e.symm X)) : A) = _
  rw [coe_lieEquivToIdentityComponent, coe_adjoint_apply,
    ← coe_lieEquivToIdentityComponent, LieEquiv.apply_symm_apply, R.ad_apply]

/-- The image of a Lie subalgebra of `Lie(G⁰)` by the adjoint action of an element of `G`. -/
def identityComponentConjCartan (a : G) (𝔱 : LieSubalgebra ℝ (S).lieAlgebra) :
    LieSubalgebra ℝ (S).lieAlgebra :=
  𝔱.map (R.identityComponentAdjoint a).toLieHom

/-- Restriction of the ambient adjoint action to a Cartan and its image. -/
def identityComponentCartanConjEquiv (a : G) (𝔱 : LieSubalgebra ℝ (S).lieAlgebra) :
    𝔱 ≃ₗ⁅ℝ⁆ R.identityComponentConjCartan a 𝔱 :=
  (R.identityComponentAdjoint a).lieSubalgebraMap 𝔱

@[simp] theorem coe_identityComponentCartanConjEquiv (a : G)
    (𝔱 : LieSubalgebra ℝ (S).lieAlgebra) (X : 𝔱) :
    (R.identityComponentCartanConjEquiv a 𝔱 X : (S).lieAlgebra) = R.identityComponentAdjoint a X :=
  rfl

/-- Transport a form by precomposition with inverse adjoint action on the Cartan. -/
def identityComponentCartanConjForms (a : G) (𝔱 : LieSubalgebra ℝ (S).lieAlgebra) :
    (𝔱 →ₗ[ℝ] ℂ) ≃ₗ[ℝ] (R.identityComponentConjCartan a 𝔱 →ₗ[ℝ] ℂ) :=
  (R.identityComponentCartanConjEquiv a 𝔱).toLinearEquiv.arrowCongr (LinearEquiv.refl ℝ ℂ)

@[simp] theorem identityComponentCartanConjForms_apply (a : G)
    (𝔱 : LieSubalgebra ℝ (S).lieAlgebra) (α : 𝔱 →ₗ[ℝ] ℂ) (X : 𝔱) :
    R.identityComponentCartanConjForms a 𝔱 α (R.identityComponentCartanConjEquiv a 𝔱 X) =
      α X := by
  let e := R.identityComponentCartanConjEquiv a 𝔱
  change α (e.symm (e X)) = _
  rw [LieEquiv.symm_apply_apply]

private theorem identityComponentAdjoint_mem_realKAlgebra_iff (a : G) (ha : a ∈ R.maximalCompact)
    (X : (S).lieAlgebra) :
    R.identityComponentAdjoint a X ∈ (S).realKAlgebra ↔ X ∈ (S).realKAlgebra := by
  simp only [mem_realKAlgebra, R.coe_identityComponentAdjoint]
  change R.dagger (R.ad a (X : A)) = -R.ad a (X : A) ↔ R.dagger (X : A) = -(X : A)
  have hi : Function.Injective (R.ad a) := by
    apply Function.LeftInverse.injective (g := R.ad a⁻¹)
    intro x
    simpa only [inv_inv] using R.ad_ad_inv a⁻¹ x
  rw [← R.ad_dagger_of_mem_maximalCompact ha, ← map_neg, hi.eq_iff]

/-- A compact element of `G` carries a compact Cartan of `Lie(G⁰)` to a compact Cartan. -/
theorem isCompactCartan_identityComponentConjCartan (a : G)
    (𝔱 : LieSubalgebra ℝ (S).lieAlgebra) (ha : a ∈ R.maximalCompact)
    (ht : (S).IsCompactCartan 𝔱) : (S).IsCompactCartan (R.identityComponentConjCartan a 𝔱) := by
  let : 𝔱.IsCartanSubalgebra := ht.1
  refine ⟨LieSubalgebra.isCartanSubalgebra_map (R.identityComponentAdjoint a) 𝔱, ?_⟩
  rintro _ ⟨X, hX, rfl⟩
  exact (R.identityComponentAdjoint_mem_realKAlgebra_iff a ha X).mpr (ht.2 hX)

/-- Complexified adjoint action transports the joint eigenspaces of the Cartan action. -/
theorem identityComponentComplexAdjoint_mem_rootSpace_iff (a : G)
    (𝔱 : LieSubalgebra ℝ (S).lieAlgebra) (α : 𝔱 →ₗ[ℝ] ℂ)
    (Y : (S).complexLieAlgebra) :
    R.identityComponentComplexAdjoint a Y ∈ (S).rootSpace (R.identityComponentConjCartan a 𝔱)
        (R.identityComponentCartanConjForms a 𝔱 α) ↔
      Y ∈ (S).rootSpace 𝔱 α := by
  let b := R.identityComponentComplexAdjoint a
  let e := R.identityComponentCartanConjEquiv a 𝔱
  let F := R.identityComponentCartanConjForms a 𝔱
  rw [(S).mem_rootSpace, (S).mem_rootSpace]
  have hbr (X : 𝔱) :
      ⁅(1 : ℂ) ⊗ₜ[ℝ] (e X : (S).lieAlgebra), b Y⁆ =
        b ⁅(1 : ℂ) ⊗ₜ[ℝ] (X : (S).lieAlgebra), Y⁆ := by
    rw [LieEquiv.map_lie]
    rw [coe_identityComponentCartanConjEquiv, R.identityComponentComplexAdjoint_tmul]
  constructor
  · intro hm X
    apply b.injective
    change b _ = b (α X • Y)
    rw [map_smul, ← hbr]
    have hX := hm (e X)
    change ⁅(1 : ℂ) ⊗ₜ[ℝ] (e X : (S).lieAlgebra), b Y⁆ = F α (e X) • b Y at hX
    rw [identityComponentCartanConjForms_apply] at hX
    exact hX
  · intro hm X
    obtain ⟨X, rfl⟩ := e.surjective X
    change ⁅(1 : ℂ) ⊗ₜ[ℝ] (e X : (S).lieAlgebra), b Y⁆ = F α (e X) • b Y
    rw [hbr, hm X, map_smul, identityComponentCartanConjForms_apply]

private theorem map_rootSpace_identityComponentComplexAdjoint (a : G)
    (𝔱 : LieSubalgebra ℝ (S).lieAlgebra) (α : 𝔱 →ₗ[ℝ] ℂ) :
    ((S).rootSpace 𝔱 α).map (R.identityComponentComplexAdjoint a).toLinearEquiv.toLinearMap =
      (S).rootSpace (R.identityComponentConjCartan a 𝔱) (R.identityComponentCartanConjForms a 𝔱 α) := by
  let b := R.identityComponentComplexAdjoint a
  ext Y
  obtain ⟨Y, rfl⟩ := b.surjective Y
  change (∃ X ∈ (S).rootSpace 𝔱 α, b X = b Y) ↔
    R.identityComponentComplexAdjoint a Y ∈ (S).rootSpace (R.identityComponentConjCartan a 𝔱)
      (R.identityComponentCartanConjForms a 𝔱 α)
  rw [R.identityComponentComplexAdjoint_mem_rootSpace_iff]
  exact ⟨fun ⟨X, hX, hXY⟩ => b.injective hXY ▸ hX, fun hY => ⟨Y, hY, rfl⟩⟩

/-- The correspondence of root spaces identifies the roots of the two Cartans. -/
theorem isRoot_identityComponentCartanConjForms_iff (a : G)
    (𝔱 : LieSubalgebra ℝ (S).lieAlgebra) (α : 𝔱 →ₗ[ℝ] ℂ) :
    (S).IsRoot (R.identityComponentConjCartan a 𝔱) (R.identityComponentCartanConjForms a 𝔱 α) ↔
      (S).IsRoot 𝔱 α := by
  let F := R.identityComponentCartanConjForms a 𝔱
  unfold IsRoot
  have hne : F α ≠ 0 ↔ α ≠ 0 := by
    rw [← F.map_zero, F.injective.ne_iff]
  rw [hne, ← R.map_rootSpace_identityComponentComplexAdjoint a 𝔱, Submodule.map_ne_bot_iff]

private theorem map_kAlgebra_identityComponentComplexAdjoint (a : G) (ha : a ∈ R.maximalCompact) :
    (S).kAlgebra.toSubmodule.map (R.identityComponentComplexAdjoint a).toLinearEquiv.toLinearMap =
      (S).kAlgebra.toSubmodule := by
  let e := R.identityComponentAdjoint a
  rw [(S).kAlgebra_toSubmodule_eq_span, Submodule.map_span, Set.image_image]
  congr 1
  ext Y
  constructor
  · rintro ⟨X, hX, rfl⟩
    refine ⟨e X, (R.identityComponentAdjoint_mem_realKAlgebra_iff a ha X).mpr hX, ?_⟩
    exact (R.identityComponentComplexAdjoint_tmul a 1 X).symm
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨X, rfl⟩ := e.surjective X
    refine ⟨X, (R.identityComponentAdjoint_mem_realKAlgebra_iff a ha X).mp hX, ?_⟩
    exact R.identityComponentComplexAdjoint_tmul a 1 X

/-- Compactness of roots is preserved in both directions. -/
theorem isCompactRoot_identityComponentCartanConjForms_iff (a : G)
    (𝔱 : LieSubalgebra ℝ (S).lieAlgebra) (ha : a ∈ R.maximalCompact) (α : 𝔱 →ₗ[ℝ] ℂ) :
    (S).IsCompactRoot (R.identityComponentConjCartan a 𝔱)
        (R.identityComponentCartanConjForms a 𝔱 α) ↔
      (S).IsCompactRoot 𝔱 α := by
  let b := R.identityComponentComplexAdjoint a
  unfold IsCompactRoot
  rw [R.isRoot_identityComponentCartanConjForms_iff]
  apply and_congr_right
  intro _
  rw [← R.map_rootSpace_identityComponentComplexAdjoint a 𝔱]
  conv_lhs => rw [← R.map_kAlgebra_identityComponentComplexAdjoint a ha]
  exact Submodule.map_le_map_iff_of_injective b.toLinearEquiv.injective _ _

private theorem corootVector_identityComponentCartanConjForms (a : G)
    (𝔱 : LieSubalgebra ℝ (S).lieAlgebra) (ha : a ∈ R.maximalCompact)
    (ht : (S).IsCompactCartan 𝔱) (α : 𝔱 →ₗ[ℝ] ℂ) :
    (S).corootVector (R.identityComponentConjCartan a 𝔱)
        (R.identityComponentCartanConjForms a 𝔱 α) =
      R.identityComponentCartanConjEquiv a 𝔱 ((S).corootVector 𝔱 α) := by
  let 𝔱' := R.identityComponentConjCartan a 𝔱
  let e := R.identityComponentCartanConjEquiv a 𝔱
  let F := R.identityComponentCartanConjForms a 𝔱
  let H := (S).corootVector 𝔱 α
  have ht' := R.isCompactCartan_identityComponentConjCartan a 𝔱 ha ht
  have hH : (S).IsCorootVector 𝔱 α H :=
    (S).isCorootVector_corootVector 𝔱 ((S).existsUnique_isCorootVector ht.1 α).exists
  have hvec : (S).IsCorootVector 𝔱' (F α) (e H) := by
    intro Z
    obtain ⟨X, rfl⟩ := e.surjective Z
    change -traceForm ((e H : (S).lieAlgebra) : A) ((e X : (S).lieAlgebra) : A) =
      (F α (e X)).im
    change -traceForm (R.identityComponentAdjoint a H : A)
      (R.identityComponentAdjoint a X : A) = (F α (e X)).im
    rw [R.coe_identityComponentAdjoint, R.coe_identityComponentAdjoint,
      R.identityComponentCartanConjForms_apply]
    let d := R.lieEquivToIdentityComponent
    have htrace := R.traceForm_adjoint a (d.symm H) (d.symm X)
    rw [coe_adjoint_apply, coe_adjoint_apply, ← R.ad_apply, ← R.ad_apply] at htrace
    change -traceForm (R.ad a (d.symm H : A)) (R.ad a (d.symm X : A)) = (α X).im
    rw [htrace]
    exact hH X
  obtain ⟨_, _, huniq⟩ := (S).existsUnique_isCorootVector ht'.1 (F α)
  exact (huniq _ ((S).isCorootVector_corootVector 𝔱' ⟨e H, hvec⟩)).trans (huniq _ hvec).symm

/-- Root pairings transport by invariance of the trace form under the adjoint action. -/
theorem rootPairing_identityComponentCartanConjForms (a : G)
    (𝔱 : LieSubalgebra ℝ (S).lieAlgebra) (ha : a ∈ R.maximalCompact)
    (ht : (S).IsCompactCartan 𝔱) (lam α : 𝔱 →ₗ[ℝ] ℂ) :
    (S).rootPairing (R.identityComponentConjCartan a 𝔱)
        (R.identityComponentCartanConjForms a 𝔱 lam) (R.identityComponentCartanConjForms a 𝔱 α) =
      (S).rootPairing 𝔱 lam α := by
  simp only [rootPairing, R.corootVector_identityComponentCartanConjForms a 𝔱 ha ht,
    R.identityComponentCartanConjForms_apply]

end Langlands.RealReductive.RealReductiveGroup
