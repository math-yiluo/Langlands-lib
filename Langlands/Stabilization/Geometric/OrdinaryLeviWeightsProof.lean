import Langlands.Stabilization.Geometric.OrdinaryLeviWeights
import Langlands.Stabilization.Geometric.LeviRearrangementProof

/-! # Specialization of the orbit count to the ordinary global weights -/

noncomputable section

universe u v w r s

namespace Langlands.Stabilization.Geometric

open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter Coefficient

namespace OrdinaryLeviWeights

private theorem connected_neutral {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (U : Subgroup G) : ConnectedSpace (neutral U) := by
  apply isConnected_iff_connectedSpace.mp
  have he : (neutral U : Set G) = connectedComponentIn (U : Set G) 1 := by
    rw [connectedComponentIn_eq_image (show (1 : G) ∈ (U : Set G) from U.one_mem)]
    rfl
  rw [he]
  exact isConnected_connectedComponentIn_iff.mpr U.one_mem

private theorem trivial_twist {W : Type s} [Group W] (L : MatrixLGroup W) :
    componentOrder (kappaG L.untwisted) = 1 := by
  have he : kappaG L.untwisted = neutral (fixedG L.untwisted) := by
    apply inf_eq_left.mpr
    intro x _
    rw [Subgroup.mem_centralizer_iff]
    rintro y (rfl : y = L.untwisted.twist)
    change (1 : ComplexGL L.untwisted.n) * x = x * 1
    rw [one_mul, mul_one]
  rw [he, componentOrder, Subgroup.index_eq_one]
  let _ := connected_neutral (fixedG L.untwisted)
  apply eq_top_iff.mpr
  intro x _
  change x ∈ connectedComponent (1 : neutral (fixedG L.untwisted))
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  trivial

variable {F : Type} [Field F] [NumberField F]

private theorem formula {W : Type s} [Group W] [TopologicalSpace W] {L : MatrixLGroup W}
    {D : StandardEndoscopicDatum L} (A : GlobalData F D) :
    (arthurCoefficient A : ℂ) = (k A : ℂ) / barredCentreOrder D / Nat.card D.Out := by
  simp [arthurCoefficient, trivial_twist, div_eq_mul_inv]

private theorem weights (X : LeviPairOrbit.{r}) (T : OrdinaryLeviWeights.{r,s} F X) :
    (arthurCoefficient T.A : ℂ) = X.groupCoefficient ∧
    (arthurCoefficient T.B : ℂ) = X.leviCoefficient ∧
    (iLevi T.D T.E : ℂ) = X.extensionCoefficient := by
  refine ⟨?_, ?_, ?_⟩
  · rw [formula T.A, T.kernelG, T.centerG, Nat.card_congr T.outG]
    rfl
  · rw [formula T.B, ← T.descent, T.kernelG, T.centerR, Nat.card_congr T.outR]
    rfl
  · simp [iLevi, T.A.elliptic, T.centerG, T.centerR, LeviPairOrbit.extensionCoefficient,
      div_eq_mul_inv, mul_comm]

end OrdinaryLeviWeights

theorem ordinaryLeviWeights : OrdinaryLeviWeightsStatement.{u,v,w,r,s} := by
  intro F _ _
  refine ⟨OrdinaryLeviWeights.weights, ?_⟩
  intro P I J π ρ X T hπ hρ
  have h := (leviRearrangement.{u,v,w,r}.2.2 π ρ).1 X hπ hρ
  have a (p) := (OrdinaryLeviWeights.weights _ (T p)).1
  have b (p) := (OrdinaryLeviWeights.weights _ (T p)).2.1
  have c (p) := (OrdinaryLeviWeights.weights _ (T p)).2.2
  simp only [a, b, c]
  exact h

end Langlands.Stabilization.Geometric
