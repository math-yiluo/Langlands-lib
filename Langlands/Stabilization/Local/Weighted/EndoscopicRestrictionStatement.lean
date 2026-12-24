import Langlands.Stabilization.Local.Weighted.EndoscopicRestriction

/-! # Endoscopic coefficient on a class subsystem -/

open Filter Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Stabilization.Local.Weighted

open Expansions

def EndoscopicRestrictionLaws : Prop :=
  ∀ {A : Tests.{0,0}} (p : Filter A.Index)
    (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (N : ℕ) (I K : Type) [Fintype I] [Fintype K]
    (W : Type) [Group W] [TopologicalSpace W] (L : WeightedTransfer A W)
    (X : CoefficientTransfer p L F I K) (R T : EndoscopicRow.{0,0,0,0,0} X N)
    (J : Submodule ℤ (I → ℤ)) (D : EndoscopicRestriction R T J),
    (∀ i : R.Slots J, R.above i.1 J = T.above (D.project i).1 J ∧
      matrixEndoscopicFactor L.datum (R.E i.1).datum * D.factor i =
        (D.Z.relIndex D.ZJ : ℂ)⁻¹ * matrixEndoscopicFactor L.datum (T.E (D.project i).1).datum) ∧
    ∀ δ : stableFibre X.p' X.s, D.StableComparison δ →
      (∀ i : R.Slots J, R.transferTerm J i (R.stableTerm J i δ) = D.factor i •
        D.map (T.transferTerm J (D.project i) (T.stableTerm J (D.project i) δ))) ∧
      rhoEndoscopicJ R J δ = D.map (rhoEndoscopicJ T J δ) ∧
      ∀ (O : OrbitalWeights.{0,0,0,0,0,0} R) (U : OrbitalWeights.{0,0,0,0,0,0} T),
        EndoscopicRestriction.SameWeights J O U →
        rhoEndoscopicJ T J δ = U.rho J (X.fibre δ) → rhoEndoscopicJ R J δ = O.rho J (X.fibre δ)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.EndoscopicRestrictionLaws
