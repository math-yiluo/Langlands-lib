import Langlands.Geometry.Building.FullValidity.Assignment

/-! # Connected transport and strong transitivity on the rational reduced building -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Pointwise CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building

/-- Rational apartment transport and strong transitivity in the simply connected
image. The point and model comparisons use the same connected fixer. -/
def PrasadRationalStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom],
    IsConnectedReductive G → ∀ D : KPBuildingDatum G, D.SatisfiesGroupAxioms →
    let P := D.base
    (∀ y : P.ReducedBuilding,
      P.IsParahoricAt y (P.zeroSubgroup ⊓ P.fixer y) ∧
      (∀ Q, P.IsParahoricAt y Q → Q = P.zeroSubgroup ⊓ P.fixer y) ∧
      P.zeroSubgroup ⊓ P.fixer y ≤ P.compactStabilizer y) ∧
    (∀ Ω : BuildingModelIndex P.toValuationBuildingData,
      (D.models.model Ω).neutral.integralPoints =
        ⨅ y ∈ Ω.val, P.zeroSubgroup ⊓ P.fixer y) ∧
    ∀ A₁ A₂ : Set P.ReducedBuilding, P.IsApartment A₁ → P.IsApartment A₂ →
      (∃ g ∈ P.simplyConnectedImage, g • A₁ = A₂ ∧
        g ∈ P.zeroSubgroup ⊓ P.pointwiseFixer (A₁ ∩ A₂)) ∧
      (∀ Ω : Set P.ReducedBuilding, Ω.Finite → Ω.Nonempty → Ω ⊆ A₁ ∩ A₂ →
        ∃ I : BuildingModelIndex P.toValuationBuildingData, I.val = Ω ∧
        ∃ g ∈ P.simplyConnectedImage, g • A₁ = A₂ ∧
          g ∈ (D.models.model I).neutral.integralPoints ∧
          ∀ y ∈ Ω, ∀ Q, P.IsParahoricAt y Q → g ∈ Q) ∧
      (∀ C₁ C₂ : Set P.ReducedBuilding, P.IsChamber C₁ → P.IsChamber C₂ →
        C₁ ⊆ A₁ → C₂ ⊆ A₂ → ∃ g ∈ P.simplyConnectedImage, g • A₁ = A₂ ∧ g • C₁ = C₂)

end Langlands.Geometry.Building
