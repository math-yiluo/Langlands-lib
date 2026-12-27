import Langlands.Endoscopy.Weighted.DiagonalMonodromyDegree
import Langlands.Endoscopy.Weighted.ToralDegreeComponents

/-! # Fine symmetry characters of a finite diagonal lift -/


noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 14000

variable {D : BasedDatum}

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

open CentralProjection Multiplicative

/-- Characters of the fine symmetry group in coordinates of the original Levi. -/
def globalDuality : LocalDuality.Components (LocalDuality.cocharacterAction (δ)) ≃*
    (Multiplicative (LinearMap.ker U.globalDegree) →* ℂˣ) :=
  dualityOn (δ) U.globalDegree_kernel

/-- Restrict a fixed dual torus point to the degree-zero cocharacter classes. -/
def fineCharacter : (originalSystem D (δ)).fixed →*
    (Multiplicative (LinearMap.ker U.globalDegree) →* ℂˣ) :=
  U.globalDuality.toMonoidHom.comp (fixedComponent (δ))

theorem fineCharacter_surjective : Function.Surjective U.fineCharacter :=
  U.globalDuality.surjective.comp (fixedComponent_surjective (δ))

theorem fineCharacter_apply (κ : (originalSystem D (δ)).fixed) (c : LinearMap.ker U.globalDegree) :
    U.fineCharacter κ (ofAdd c) = (characterEquiv (δ)).symm κ (ofAdd c.val) :=
  dualityOn_apply (δ) U.globalDegree_kernel κ c

theorem fineCharacter_zeroProject (κ : (originalSystem D (δ)).fixed)
    (y : LinearMap.ker (leviDegree σ M)) :
    U.fineCharacter κ (ofAdd (U.zeroProject y)) = κ.val (ofAdd y.val) :=
  U.fineCharacter_apply κ _

theorem fineCharacter_eq_iff (κ η : (originalSystem D (δ)).fixed) :
    U.fineCharacter κ = U.fineCharacter η ↔
      ∀ y : D.Y, leviDegree σ M y = 0 → κ.val (ofAdd y) = η.val (ofAdd y) := by
  change U.globalDuality (fixedComponent (δ) κ) = U.globalDuality (fixedComponent (δ) η) ↔ _
  rw [U.globalDuality.injective.eq_iff, fixedComponent_eq_iff (δ) U.globalDegree_kernel]
  simp only [LinearMap.mem_ker, U.globalDegree_project]

/-- The endoscopic fixed centre acting by characters of the fine symmetry group. -/
def fineCenter : (originalSystem D ρ).center S →*
    (Multiplicative (LinearMap.ker U.globalDegree) →* ℂˣ) :=
  U.fineCharacter.comp (Subgroup.inclusion U.center_le_global)

theorem fineCenter_apply (κ : (originalSystem D ρ).center S) (c : LinearMap.ker U.globalDegree) :
    U.fineCenter κ (ofAdd c) = U.centerCharacter κ (ofAdd c.val) :=
  U.fineCharacter_apply (Subgroup.inclusion U.center_le_global κ) c

theorem fineCenter_zeroProject (κ : (originalSystem D ρ).center S)
    (y : LinearMap.ker (leviDegree σ M)) :
    U.fineCenter κ (ofAdd (U.zeroProject y)) = κ.val (ofAdd y.val) :=
  U.fineCenter_apply κ _

theorem rep_fineCenter (a : R.parameters.Lift) (y : LinearMap.ker (leviDegree σ M)) :
    U.fineCenter ⟨R.rep a, R.rep_mem a⟩ (ofAdd (U.zeroProject y)) = R.rep a (ofAdd y.val) :=
  U.fineCenter_zeroProject _ _

/-- Coroot relations in the degree-zero group. -/
def fineRelations (T : Set D.I) : Submodule ℤ (LinearMap.ker U.globalDegree) :=
  (corootRelations (δ) T).comap (LinearMap.ker U.globalDegree).subtype

/-- The image of the fixed endoscopic centre is the annihilator of the endoscopic coroots. -/
theorem mem_fineCenter_range (χ : Multiplicative (LinearMap.ker U.globalDegree) →* ℂˣ) :
    χ ∈ U.fineCenter.range ↔ ∀ c ∈ U.fineRelations S, χ (ofAdd c) = 1 := by
  constructor
  · rintro ⟨κ, rfl⟩ c hc
    rw [U.fineCenter_apply]
    have h : corootRelations (δ) S ≤
        LinearMap.ker (U.centerCharacter κ).toAdditiveRight.toIntLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      exact κ.property.2 i hi
    exact h hc
  · intro h
    obtain ⟨κ, rfl⟩ := U.fineCharacter_surjective χ
    have hk : κ.val ∈ (originalSystem D ρ).center S := by
      rw [← U.global_center]
      refine ⟨κ.property, fun i hi => ?_⟩
      have hr : project (δ) (D.datum.coroot i) ∈ corootRelations (δ) S :=
        Submodule.subset_span ⟨i, hi, rfl⟩
      let c : LinearMap.ker U.globalDegree :=
        ⟨project (δ) (D.datum.coroot i), U.corootRelations_le_kernel R.subset hr⟩
      exact (U.fineCharacter_apply κ c).symm.trans (h c hr)
    exact ⟨⟨κ.val, hk⟩, rfl⟩

end RootInduction.DiagonalModel.FiniteLift
end Langlands.Endoscopy.Weighted
