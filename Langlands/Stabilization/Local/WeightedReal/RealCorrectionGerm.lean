import Langlands.Stabilization.Local.WeightedReal.RealCorrection
import Langlands.Stabilization.Local.WeightedReal.ProjectedCorrection

/-! # Logarithmic coefficients of the real pole calculations -/

noncomputable section

open CategoryTheory AlgebraicGeometry Classical
open Langlands.GroupScheme Langlands.GMFamily Langlands.Endoscopy
open Langlands.Stabilization.Local.Weighted SimultaneousTransfer
open scoped CategoryTheory.MonObj RealInnerProductSpace

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.LogGerms

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (R : Finset E) (a L K : Submodule ℝ E)

/-- Scalar coefficient in the root direction, set to zero at the zero vector. -/
def poleScalar (ρ : L → L) (α : L) : ℝ := ⟪α, ρ α⟫ / ⟪α, α⟫

/-- Chamber limit in the logarithmic chart of the real Levi, pulled back by `H ↦ H_L`. -/
def realLeviValue (c : L → Finset E → StrongDual ℝ L → ℂ) (H : regular R a) : ℂ :=
  leviCorrection R L K (c (L.orthogonalProjectionOnto H.val.val))

/-- The signed-root formula uses the parameter `iΛ/2` and unit scaling of the roots. -/
def RealPoleExpansion (ρ : L → L) (c : L → Finset E → StrongDual ℝ L → ℂ) : Prop :=
  (∀ α, ρ α = poleScalar L ρ α • α) ∧
  realLeviValue R a L L c = 1 ∧
  ∀ K ∈ leviSpaces R a, K ≤ L →
    realLeviValue R a L K c = projectedRootSum R a L K (poleScalar L ρ) (fun _ => ⟨1, one_ne_zero⟩) ∧
    realLeviValue R a L K c ∈ logFunctions R a

/-- For the ordinary root system, both real pole prescriptions and their difference
produce logarithmic Levi coefficients. The rank-one coroot lies on the root line. -/
def RealCorrectionGermStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} {p : rationalPoints M}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a L : Submodule ℝ E) (C : RealCorrection D p R L) : Prop :=
  IsRootSet R → IsLeviSpace R a → L ∈ leviSpaces R a →
  (∀ β : C.roots, ∃ t : ℝ, (C.tests β).coroot = t • β.val) →
  (∀ H : regular R a, L.orthogonalProjectionOnto H.val.val ∈
    regularHeights ((restrictedRoots L R).erase 0)) ∧
  RealPoleExpansion R a L C.modified C.mwFamily ∧
  RealPoleExpansion R a L C.original C.arthurFamily ∧
  RealPoleExpansion R a L (C.modified - C.original)
    (fun H => correctionFamily L (C.modified - C.original) (expRootBase H))

#check RealCorrectionGermStatement

end Langlands.Stabilization.Local.WeightedReal.LogGerms
