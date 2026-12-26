import Langlands.Stabilization.Local.WeightedReal.RealCorrectionGerm
import Langlands.Stabilization.Local.WeightedReal.ModifiedProduct

/-! # Comparison of Arthur and modified real correction germs -/

noncomputable section

open CategoryTheory AlgebraicGeometry Classical
open Langlands.GroupScheme Langlands.GMFamily Langlands.Endoscopy
open Langlands.Stabilization.Local.Weighted SimultaneousTransfer
open Langlands.Endoscopy.Weighted
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.LogGerms

/-- Sum the comparison primes over the parabolics with Levi split space `K`.
The argument `x` is a height, and the spectral variable has already gone to zero. -/
def residualSum {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (L K : Submodule ℝ E) (d : L → L) (x : L) : ℂ :=
  let I := indivisibleRoots ((restrictedRoots L R).erase 0)
  ∑ Q ∈ parabolics R K, comparisonPrime R L (correctionFamily L d (residualBase I x)) Q

/-- Apply MW II.1.5 in the logarithmic algebra of V.6.1–2. The residual
sums can be evaluated at zero modulo weak equivalence, even after multiplication
by a logarithmic representative on the initial split space. -/
def RealComparisonGermStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} {p : rationalPoints M}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a L : Submodule ℝ E) (C : RealCorrection D p R L) : Prop :=
  IsRootSet R → IsLeviSpace R a → L ∈ leviSpaces R a →
  (∀ β : C.roots, ∃ t : ℝ, (C.tests β).coroot = t • β.val) →
  IndivisibleSystem C.roots (indivisibleRoots C.roots) →
  IndivisibleSystem C.realRoots (indivisibleRoots C.realRoots) →
  IndivisibleSystem ((restrictedRoots L R).erase 0)
    (indivisibleRoots ((restrictedRoots L R).erase 0)) →
  let d := C.modified - C.original
  let x := fun H : regular R a => L.orthogonalProjectionOnto H.val.val
  let A := fun K => realLeviValue R a L K C.arthurFamily
  let u := fun H => familyZeroValue R L (C.mwFamily (x H))
  let v := fun H => ∑ K ∈ leviSpaces R L, A K H * residualSum R L K d 0
  (∀ H, u H = ∑ K ∈ leviSpaces R L, A K H * residualSum R L K d (x H)) ∧
  u ∈ logFunctions R a ∧ v ∈ logFunctions R a ∧ WeaklyEquivalent R a u v ∧
  ∀ m : logFunctions R a, WeaklyEquivalent R a (m.val * u) (m.val * v)

end Langlands.Stabilization.Local.WeightedReal.LogGerms
