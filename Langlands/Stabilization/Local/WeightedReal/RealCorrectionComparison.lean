import Langlands.Stabilization.Local.WeightedReal.RealCorrection

/-! # Comparison after both restrictions of the centralizer roots -/

noncomputable section

open CategoryTheory AlgebraicGeometry Classical Filter
open Langlands.GroupScheme Langlands.Endoscopy Langlands.GMFamily
open Langlands.Stabilization.Local.Weighted SimultaneousTransfer
open scoped CategoryTheory.MonObj ContDiff Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The comparison in MW II.1.5 for the two real rank-one prescriptions.
Only the partitions into positive multiples are needed from root geometry. -/
def RealCorrectionComparisonStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} {p : rationalPoints M}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} (C : RealCorrection D p R a) : Prop :=
  let T := (restrictedRoots a R).erase 0
  let I := indivisibleRoots T
  IndivisibleSystem C.roots (indivisibleRoots C.roots) →
  IndivisibleSystem C.realRoots (indivisibleRoots C.realRoots) →
  IndivisibleSystem T I →
  let d := C.modified - C.original
  let c := fun H => correctionFamily a d (expRootBase H)
  let r := fun H => correctionFamily a d (residualBase I H)
  (∀ β ∈ indivisibleRoots C.realRoots,
    ∑ δ ∈ positiveMultiples C.realRoots β, C.modifiedVector δ = C.arthurVector β) ∧
  (∀ α ∈ I, ∑ δ ∈ positiveMultiples T α, d δ = 0) ∧
  (∀ H, C.mwFamily H = familyMul a (c H) (C.arthurFamily H)) ∧
  (∀ S ∈ parabolics R a,
    ContDiff ℝ ∞ (fun z : a × StrongDual ℝ a => r z.1 S z.2) ∧
    ∀ H ∈ regularHeights T, c H S = r H S) ∧
  (𝓝[regularHeights T] (0 : a)).NeBot ∧
  ∀ (Q : Finset E) (Λ : StrongDual ℝ a),
    Tendsto (fun H => dPrime R a (c H) Q Λ) (𝓝[regularHeights T] (0 : a))
      (𝓝 (dPrime R a (r 0) Q Λ))

#check RealCorrectionComparisonStatement

end Langlands.Stabilization.Local.WeightedReal
