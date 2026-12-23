import Langlands.Stabilization.Local.WeightedReal.RealCorrectionComparison
import Langlands.Stabilization.Local.WeightedReal.SpectralVariation

/-! # Spectral values of real correction factors on each Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry Classical Filter
open Langlands.GroupScheme Langlands.Endoscopy Langlands.GMFamily
open Langlands.Stabilization.Local.Weighted SimultaneousTransfer
open Langlands.Endoscopy.Weighted
open scoped CategoryTheory.MonObj ContDiff Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The original, modified and comparison coefficients give families with
finite spectral values on every Levi. The comparison values extend smoothly
in the real logarithmic coordinates across the root walls. -/
def RealLeviCorrectionStatement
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
  ∀ L ∈ leviSpaces R a,
    let U := R.filter fun β => restrictedRoot L β = 0
    let l := 𝓝[weightRegular U a] (0 : StrongDual ℝ a)
    l.NeBot ∧
    (∀ ρ : a → a, ρ = C.original ∨ ρ = C.modified ∨ ρ = d →
      ∀ b : a → ℝ, IsFamily U a (correctionFamily a ρ b) ∧
        Tendsto (cM U a (correctionFamily a ρ b)) l
          (𝓝 (leviCorrection R a L (correctionFamily a ρ b)))) ∧
    ContDiff ℝ ∞ (fun H => leviCorrection R a L (r H)) ∧
    (∀ H ∈ regularHeights T, leviCorrection R a L (c H) = leviCorrection R a L (r H)) ∧
    Tendsto (fun H => leviCorrection R a L (c H)) (𝓝[regularHeights T] (0 : a))
      (𝓝 (leviCorrection R a L (r 0)))

#check RealLeviCorrectionStatement

end Langlands.Stabilization.Local.WeightedReal
