import Langlands.Stabilization.Local.WeightedReal.RealLeviCorrection

/-! # The comparison of original and modified products on the real torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry Classical Filter
open Langlands.GroupScheme Langlands.Endoscopy Langlands.GMFamily
open Langlands.Stabilization.Local.Weighted SimultaneousTransfer
open Langlands.Endoscopy.Weighted
open scoped CategoryTheory.MonObj ContDiff Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The prime coefficients have smooth extensions in the height variable.
They express the modified Levi sum in terms of the original face products. -/
def ModifiedProductStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} {p : rationalPoints M}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} (C : RealCorrection D p R a) : Prop :=
  let T := (restrictedRoots a R).erase 0
  let I := indivisibleRoots T
  IsRootSet R → IsLeviSpace R a →
  (∀ β : C.roots, ∃ t : ℝ, (C.tests β).coroot = t • β.val) →
  IndivisibleSystem C.roots (indivisibleRoots C.roots) →
  IndivisibleSystem C.realRoots (indivisibleRoots C.realRoots) →
  IndivisibleSystem T I →
  let d := C.modified - C.original
  let c := fun H => correctionFamily a d (expRootBase H)
  let r := fun H => correctionFamily a d (residualBase I H)
  (∀ Q ∈ faces R a,
    ContDiff ℝ ∞ (fun H => comparisonPrime R a (r H) Q) ∧
    (∀ H ∈ regularHeights T, comparisonPrime R a (c H) Q = comparisonPrime R a (r H) Q) ∧
    Tendsto (fun H => comparisonPrime R a (c H) Q) (𝓝[regularHeights T] (0 : a))
      (𝓝 (comparisonPrime R a (r 0) Q))) ∧
  ∀ (H : a) (v : Finset E → StrongDual ℝ a → ℂ), IsFamily R a v →
    (∑ L ∈ leviSpaces R a, leviCorrection R a L (C.mwFamily H) *
      familyZeroValue R L (inducedFamily R L a v)) =
    ∑ Q ∈ faces R a, comparisonPrime R a (c H) Q *
      (∑ L ∈ leviSpaces (leviRoots R Q) a,
        leviCorrection (leviRoots R Q) a L (C.arthurFamily H) *
          familyZeroValue (leviRoots R Q) L
            (inducedFamily (leviRoots R Q) L a (fun S => v (Q ∪ S))))

#check ModifiedProductStatement

end Langlands.Stabilization.Local.WeightedReal
