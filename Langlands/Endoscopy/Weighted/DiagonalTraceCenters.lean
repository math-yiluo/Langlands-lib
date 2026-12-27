import Langlands.Endoscopy.Weighted.DiagonalDegreeComponents
import Langlands.Endoscopy.Weighted.ToralNeutralDegree
import Langlands.Endoscopy.Weighted.RootSplitting
import Langlands.Endoscopy.Weighted.FineLeviTwists

/-! # Centre indices in the fine trace of a finite diagonal lift -/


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

/-- Imposing all original Levi coroots recovers the original fixed centre. -/
theorem global_original_center : (originalSystem D (δ)).center M = (originalSystem D σ).center M := by
  apply le_antisymm
  · intro κ h
    have he : κ ∈ (originalSystem D ρ).center S := by
      rw [← U.global_center]
      exact ⟨h.1, fun i hi => h.2 i (R.subset hi)⟩
    refine ⟨fun g => ?_, h.2⟩
    let a := ρ g * (σ g)⁻¹
    have ha : dualAction D a κ = κ := ToralGaloisAction.fixes_of_coroot (S := M) h.2 (R.twist g)
    apply (dualAction D a).injective
    rw [← MulAut.mul_apply, ← map_mul, show a * σ g = ρ g by exact inv_mul_cancel_right _ _, ha]
    exact he.1 g
  · intro κ h
    exact ⟨U.center_le_global (R.center_le h), h.2⟩

/-- The neutral subgroup used in the original and endoscopic Levi traces. -/
def neutral : Subgroup (DualTorus D) := dualNeutral D (originalSystem D (δ)).fixed

theorem neutral_endoscopic : U.neutral = dualNeutral D ((originalSystem D ρ).center S) := by
  rw [← U.global_center, dualNeutral_center]
  · rfl
  · rw [ker_degree, ← U.globalDegree_kernel]
    exact U.corootRelations_le_kernel R.subset

theorem neutral_original : U.neutral = dualNeutral D ((originalSystem D σ).center M) := by
  rw [← U.global_original_center, dualNeutral_center]
  · rfl
  · rw [ker_degree, ← U.globalDegree_kernel]
    exact U.corootRelations_le_kernel le_rfl

theorem neutral_le : U.neutral ≤ (originalSystem D σ).center M := by
  rw [U.neutral_original]
  rintro _ ⟨κ, _, rfl⟩
  exact κ.property

theorem neutral_index : U.neutral.relIndex (originalSystem D (δ)).fixed =
    Nat.card (LinearMap.ker U.globalDegree) := by
  rw [neutral, relIndex_dualNeutral_fixed, ker_degree, U.globalDegree_kernel]

theorem neutral_index_ne_zero : U.neutral.relIndex (originalSystem D (δ)).fixed ≠ 0 := by
  rw [U.neutral_index]
  let := U.globalDegree_finite_kernel
  exact Nat.card_pos.ne'

theorem fineCharacter_ker : U.fineCharacter.ker = U.neutral.subgroupOf (originalSystem D (δ)).fixed := by
  rw [neutral, ← fixedComponent_ker]
  apply Subgroup.ext
  intro κ
  change U.globalDuality (fixedComponent (δ) κ) = 1 ↔ fixedComponent (δ) κ = 1
  rw [← map_one U.globalDuality, U.globalDuality.injective.eq_iff]

theorem fineCenter_ker : U.fineCenter.ker = U.neutral.subgroupOf ((originalSystem D ρ).center S) := by
  apply Subgroup.ext
  intro κ
  exact (SetLike.ext_iff.mp U.fineCharacter_ker) (Subgroup.inclusion U.center_le_global κ)

variable {ι : Type*} [PartialOrder ι] [OrderBot ι] [OrderTop ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {G : LeviSpaces ι V} {C : R.Cuts ι} (H : C.Centers G) (L : ι)

/-- The common fixed torus and the two neutral subgroups for the trace comparison at a cut. -/
def traceCenters : (H.coset.lifts L).TraceCenters where
  W := (originalSystem D (δ)).fixed
  U := U.neutral
  V := U.neutral
  original := U.neutral_le
  stable := U.neutral_le.trans R.center_le
  fixed := U.center_le_global
  originalFinite := U.neutral_index_ne_zero
  stableFinite := U.neutral_index_ne_zero

/-- Normalization in terms of the order of the degree-zero group. -/
theorem traceCenters_ratio :
    (U.neutral.relIndex ((originalSystem D σ).center M) : ℂ)⁻¹ *
        (U.neutral.relIndex ((originalSystem D ρ).center S) : ℂ) /
        Nat.card (LinearMap.ker U.globalDegree) =
      ((H.coset.lifts L).leviIndex : ℂ) / Nat.card (LinearMap.ker U.globalDegree) := by
  rw [← U.neutral_index]
  exact (U.traceCenters H L).ratio R.center_le

end RootInduction.DiagonalModel.FiniteLift
end Langlands.Endoscopy.Weighted
