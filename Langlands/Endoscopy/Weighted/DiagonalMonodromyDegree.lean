import Langlands.Endoscopy.Weighted.DiagonalMonodromyCharacters
import Langlands.Endoscopy.Weighted.ToralLeviWeights
import Langlands.Endoscopy.Weighted.ToralCorootClasses

/-! # Degree and degree-zero classes of a finite diagonal lift -/


noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 14000

variable {D : BasedDatum}

namespace ToralMonodromy
variable {Γ : Type*} [Group Γ] (σ : Γ →* D.datum.Aut) (M : Set D.I)

/-- Evaluate a geometric cocharacter on the original invariant Levi weights. -/
def leviDegree : D.Y →ₗ[ℤ] Module.Dual ℤ (leviWeights σ M) :=
  (leviWeights σ M).subtype.dualMap.comp D.datum.toLinearMap.flip

theorem leviDegree_apply (y : D.Y) (χ : leviWeights σ M) :
    leviDegree σ M y χ = D.datum.toLinearMap χ.val y := rfl

theorem leviDegree_coroot {i : D.I} (hi : i ∈ M) : leviDegree σ M (D.datum.coroot i) = 0 :=
  LinearMap.ext fun χ => χ.property.2 i hi

end ToralMonodromy

open ToralMonodromy

namespace RootInduction.DiagonalModel.FiniteLift
universe u v
variable {Γ : Type v} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {R : RootInduction ρ σ S M}
    {Q : Type u} [Field Q] [ValuativeRel Q] [TopologicalSpace Q] [IsNonarchimedeanLocalField Q]
    {π : UnramifiedQuotient Q Γ} {n : ℕ} [NeZero n] {B : R.DiagonalModel π n}
    {F E : Type u} [Field F] [Field E]
    [Algebra (B.twist.P.deckFixed true) F] [IsFractionRing (B.twist.P.deckFixed true) F]
    [Algebra (B.twist.P.rationalPatch true) E] [IsFractionRing (B.twist.P.rationalPatch true) E]
    [Algebra F E] [IsScalarTower (B.twist.P.deckFixed true) F E] [Algebra B.k F]
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (U : B.FiniteLift F E x)

local notation "δ" => U.lift.descent.datumAction

/-- The elliptic element and the fixed centre determine the endoscopic weight lattice. -/
theorem weights_endoscopic : fixedWeights (δ) = leviWeights ρ S := by
  refine (fixedWeights_eq_of_elliptic (S := S) ?_).trans (leviWeights_eq_of_center_eq U.global_center)
  obtain ⟨τ, _, he⟩ := U.lift.elliptic
  exact ⟨τ.restrictScalars F, by rw [U.lift.descent.datumAction_weight]; exact he⟩

/-- The global invariant weights are exactly the rational weights of the original Levi. -/
theorem weights_original : fixedWeights (δ) = leviWeights σ M :=
  U.weights_endoscopic.trans R.leviWeights_eq.symm

/-- The integral degree of the global cocharacter classes in original Levi coordinates. -/
def globalDegree : Classes (δ) →ₗ[ℤ] Module.Dual ℤ (leviWeights σ M) :=
  (LinearEquiv.ofEq _ _ U.weights_original.symm).dualMap.toLinearMap.comp (degree (δ))

theorem globalDegree_project (y : D.Y) :
    U.globalDegree (project (δ) y) = leviDegree σ M y := by
  apply LinearMap.ext
  intro χ
  exact degree_project (δ) y ((LinearEquiv.ofEq _ _ U.weights_original.symm) χ)

theorem globalDegree_surjective : Function.Surjective U.globalDegree :=
  (LinearEquiv.ofEq _ _ U.weights_original.symm).dualMap.surjective.comp (degree_surjective (δ))

theorem globalDegree_kernel : LinearMap.ker U.globalDegree = Submodule.torsion ℤ (Classes (δ)) := by
  rw [← ker_degree]
  ext z
  exact (LinearEquiv.ofEq _ _ U.weights_original.symm).dualMap.map_eq_zero_iff

theorem globalDegree_finite_kernel : Finite (LinearMap.ker U.globalDegree) := by
  rw [U.globalDegree_kernel, ← ker_degree]
  exact finite_ker_degree (δ)

include U in
theorem leviDegree_surjective : Function.Surjective (leviDegree σ M) := by
  intro z
  obtain ⟨c, rfl⟩ := U.globalDegree_surjective z
  obtain ⟨y, rfl⟩ := project_surjective (δ) c
  exact ⟨y, (U.globalDegree_project y).symm⟩

/-- Cocharacters of degree zero map to the degree-zero subgroup of global classes. -/
def zeroProject : LinearMap.ker (leviDegree σ M) →ₗ[ℤ] LinearMap.ker U.globalDegree :=
  (project (δ)).restrict fun y hy => by
    rw [LinearMap.mem_ker, U.globalDegree_project]
    exact hy

theorem zeroProject_surjective : Function.Surjective U.zeroProject := by
  intro z
  obtain ⟨y, hy⟩ := project_surjective (δ) z.val
  have h : y ∈ LinearMap.ker (leviDegree σ M) := by
    rw [LinearMap.mem_ker, ← U.globalDegree_project, hy]
    exact z.property
  exact ⟨⟨y, h⟩, Subtype.ext hy⟩

/-- Any collection of original Levi coroots imposes relations only on the finite kernel. -/
theorem corootRelations_le_kernel {T : Set D.I} (hT : T ⊆ M) :
    corootRelations (δ) T ≤ LinearMap.ker U.globalDegree := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  exact (U.globalDegree_project _).trans (leviDegree_coroot σ M (hT hi))

variable (q : @Ideal (integralClosure (B.twist.P.rationalPatch true) U.T)
      (inferInstance : CommRing _).toCommSemiring.toSemiring)

/-- The local class of a geometric cocharacter has the same degree after globalization. -/
theorem globalDegree_local (y : D.Y) :
    U.globalDegree (U.localToGlobal q (project (U.localDatum q) y)) = leviDegree σ M y :=
  U.globalDegree_project y

end RootInduction.DiagonalModel.FiniteLift
end Langlands.Endoscopy.Weighted
