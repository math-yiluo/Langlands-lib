import Langlands.Endoscopy.LieTrace.ProjectiveHeight
import Langlands.Group.LeftQuotient
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Finite families of matrix cutoffs on central quotients -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open Matrix QuotientIntegration
universe u v w

/-- Orbit coordinates for a line preserved by the indicated subgroup. -/
def OnOrbitSpan {Γ : Type u} [Group Γ] {F : Type v} [NormedField F] {n : ℕ}
    (A : Subgroup Γ) (σ : Γ →* GL (Fin (n + 1)) F) : Prop :=
  ∃ (m : ℕ) (ρ : Γ →* GL (Fin (m + 1)) F) (j : Fin (m + 1))
    (U : Matrix (Fin (m + 1)) (Fin (n + 1)) F) (V : Matrix (Fin (n + 1)) (Fin (m + 1)) F),
    V * U = 1 ∧ (∀ g, (σ g).val = V * (ρ g).val * U) ∧
    LinearMap.range U.mulVecLin = Submodule.span F (Set.range fun g => (ρ g).val.col j) ∧
    ∀ z : A, ∃ r : F, (ρ z.val).val *ᵥ Pi.single j 1 = r • Pi.single j 1

/-- All threshold vectors on the same compact open window use a finite list
of compact open sets on the quotient, with measurable selection of the index. -/
def MatrixCutoffStatement : Prop :=
  ∀ {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (A : Subgroup Γ), A ≤ Subgroup.center Γ →
    ∀ {F : Type v} [NormedField F] [IsUltrametricDist F]
      {J : Type w} [Fintype J] (n : J → ℕ) (σ : ∀ j, Γ →* GL (Fin (n j + 1)) F),
    (∀ j, Continuous fun g => (σ j g).val) → (∀ j, OnOrbitSpan A (σ j)) →
    (∀ j, ∀ z : A, ∃ r : F, (σ j z.val).val = r • (1 : Matrix _ _ F)) ∧
    ∀ C : Set Γ, IsCompact C → IsOpen C →
    ∃ (N : ℕ) (κ : (J → ℝ) → Fin N) (U : Fin N → Set (LeftQuotient A)),
      (∀ i, MeasurableSet {t | κ t = i}) ∧
      (∀ i, IsCompact (U i) ∧ IsOpen (U i) ∧ U i ⊆ leftQuotientMap A '' C) ∧
      ∀ t g, leftQuotientMap A g ∈ U (κ t) ↔
        (∃ z : A, z.val * g ∈ C) ∧ (∀ j, projectiveHeight (σ j g⁻¹) ≤ t j)

end Langlands.Endoscopy.LieTrace
