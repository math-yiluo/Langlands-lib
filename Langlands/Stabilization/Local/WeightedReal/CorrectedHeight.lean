import Langlands.Stabilization.Local.WeightedReal.FaceIntegral

/-! # Corrected real chamber heights in the original face integral -/

noncomputable section

open CategoryTheory AlgebraicGeometry Classical
open Langlands.GroupScheme Langlands.Endoscopy Langlands.GMFamily
open Langlands.Stabilization.Local.Weighted Langlands.Endoscopy.Weighted
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The real parabolic height after incorporating the half-parameter factors of
Arthur's original correction. Only values on chambers enter the formula. -/
def RealJData.correctedHeight
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} (X : RealJData D R a) (p : rationalPoints M)
    (H : a) (g : rationalPoints G) (P : Finset E) : a :=
  X.chamberHeight g P - ∑ α ∈ restrictedRoots a P,
    ((2 : ℝ)⁻¹ * Real.log (expRootBase H α)) • (X.correction p).original α

/-- A common translation of the corrected heights gives the original Levi sum
in every face. Its spectral value can be computed on any regular line. -/
def CorrectedHeightStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} (X : RealJData D R a) (p : rationalPoints M) : Prop :=
  let C := X.correction p
  let T := (restrictedRoots a R).erase 0
  (∀ β : C.roots, ∃ t : ℝ, (C.tests β).coroot = t • β.val) →
  IndivisibleSystem C.roots (indivisibleRoots C.roots) →
  IndivisibleSystem C.realRoots (indivisibleRoots C.realRoots) →
  IndivisibleSystem T (indivisibleRoots T) →
  ∀ (Q : faces R a) (H : a) (g : rationalPoints G) (z : a),
    let U := leviRoots R Q.val
    let h := fun S => z + X.correctedHeight p H g (Q.val ∪ S)
    let n := Module.finrank ℝ (relativeSpace U a)
    IsFamily U a (heightFamily a h) ∧
    X.arthurFaceWeight p H Q.val g = familyZeroValue U a (heightFamily a h) ∧
    ∀ Λ ∈ weightRegular U a, X.arthurFaceWeight p H Q.val g =
      (∑ S ∈ parabolics U a, (-(Complex.I * (Λ (h S) : ℂ))) ^ n * (theta a S Λ)⁻¹) /
        (n.factorial : ℂ)

#check RealJData.correctedHeight
#check CorrectedHeightStatement

end Langlands.Stabilization.Local.WeightedReal
