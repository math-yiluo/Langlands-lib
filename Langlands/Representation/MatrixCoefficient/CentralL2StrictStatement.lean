import Langlands.Representation.MatrixCoefficient.CentralL2ComparisonStatement
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Topology.AlexandrovDiscrete

/-! # Strict inclusion of smooth functions in locally constant central L² -/

noncomputable section

open MeasureTheory

namespace Langlands.Renard.CompactRepresentation

open Induction

section

local notation "D" => DihedralGroup 0
local notation "H" => DihedralGroup 3
local notation "G" => D × (ℕ → H)
local notation "Q" => G ⧸ Subgroup.center G

local instance : TopologicalSpace D := ⊥
local instance : DiscreteTopology D := ⟨rfl⟩
local instance : TopologicalSpace H := ⊥
local instance : DiscreteTopology H := ⟨rfl⟩
local instance : MeasurableSpace G := borel G
local instance : BorelSpace G := ⟨rfl⟩
local instance : MeasurableSpace Q := borel Q
local instance : BorelSpace Q := ⟨rfl⟩

/-- An explicit obstruction to the literal reading of the Remark in Renard IV.3.1.
On slice `d` of the discrete factor, test coordinate `e d` in the compact factor. -/
def CentralL2StrictStatement : Prop :=
  LocallyCompactSpace G ∧ T2Space G ∧ TotallyDisconnectedSpace G ∧
  ∃ (ν : Measure G) (_ : ν.IsHaarMeasure) (_ : ν.IsMulRightInvariant)
    (μ : Measure Q) (_ : μ.IsHaarMeasure) (_ : μ.IsMulRightInvariant),
    let χ : Subgroup.center G →* ℂˣ := 1
    let hχ : ∀ z, ‖(χ z : ℂ)‖ = 1 := by simp [χ]
    let b := centralL2Form χ hχ μ
    let i := centralL2ToLocallyConstant χ hχ μ
    ∃ (e : D ≃ ℕ) (f : CentralLocallyConstantL2 χ hχ μ)
      (T : (centralLocallyConstantL2Representation χ hχ μ).IntertwiningMap
        b.completedRepresentation),
      (∀ (d : D) (k : ℕ → H), f.val.val (d, k) =
        if k (e d) = 1 then ((2 : ℂ)⁻¹) ^ (e d) else 0) ∧
      (¬ ∃ K : OpenSubgroup G, ∀ k : K, ∀ x : G, f.val.val (x * (k : G)) = f.val.val x) ∧
      (¬ ∃ v, i v = f) ∧
      (∀ v, ¬ centralCovariantNorm χ hχ (f.val - (i v).val) =ᵐ[μ] 0) ∧
      IsCentralL2Realization χ hχ μ T ∧
      T f ∉ smoothVectors b.completedRepresentation ∧
      smoothVectors b.completedRepresentation < T.range.toSubmodule

end

end Langlands.Renard.CompactRepresentation
