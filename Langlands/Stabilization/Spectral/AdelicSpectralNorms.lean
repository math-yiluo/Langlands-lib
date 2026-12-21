import Langlands.Stabilization.Spectral.AdelicCharacter
import Langlands.TraceFormula.TwistedDiscrete.CanonicalSelection
import Langlands.Global.InfiniteAdelicComplexTangentCoordinates
import Langlands.GroupScheme.Lie.CocharacterGrading
import Langlands.Representation.RealReductive.InducedInfinitesimalCharacterStatement

/-! # Real and imaginary sizes of archimedean infinitesimal characters -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct

set_option autoImplicit false

namespace Langlands.Stabilization.Spectral

open Global Global.InfiniteAdelicGroupPoints TraceFormula.TwistedDiscrete
open Langlands.Algebra.HarishChandra

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- Euclidean size after a fixed real change of coordinates on the dual Cartan. -/
def parameterSize {n : ℕ} (S : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (u : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i, S u i ^ 2)

/-- A vector in a complexified place factor obtained by differentiating a
cocharacter of that factor at one. -/
def IsCocharacterDirection (v : ArchimedeanGL.ComplexifiedPlace F)
    (X : ComplexifiedPlaceLie F G v) : Prop :=
  ∃ χ : (Langlands.GroupScheme.Gm (Spec (CommRingCat.of (ULift.{0} ℂ)))).toGrp ⟶
      complexifiedPlaceGroup F G v,
    X = Langlands.GroupScheme.Lie.cocharacterLieVector χ

/-- Real and imaginary parameter norms on the set of infinitesimal characters.
Use a cocharacter basis of one split complex Cartan, and the same real metric
for both parts and for all representatives. -/
def AdelicTwist.IsSpectralNormPair (D : AdelicTwist F G)
    (realSize imaginarySize : CanonicalInfinitesimalCharacter F G D.smooth → ℝ) : Prop :=
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := smoothChartedSpace F G D.smooth
  letI := smoothLieGroup F G D.smooth
  letI : LieGroup 𝓘(ℝ, smoothModel F D.dim) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  let L := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, smoothModel F D.dim) (InfiniteAdelicGroupPoints F G)
  ∃ (H : LieSubalgebra ℂ L) (n : ℕ) (b : Module.Basis (Fin n) ℂ H)
      (S : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)),
    IsSplitCartan H ∧
    (∀ i v, IsCocharacterDirection (G := G) v
      (complexifiedTangentCoordinates F D.smooth (b i).val v)) ∧
    ∀ ν : CanonicalInfinitesimalCharacter F G D.smooth,
      (∃ Λ : H →ₗ[ℂ] ℂ, RealReductive.IsHarishChandraParameter H Λ ν) ∧
      ∀ Λ : H →ₗ[ℂ] ℂ, RealReductive.IsHarishChandraParameter H Λ ν →
        realSize ν = parameterSize S (fun i => (Λ (b i)).re) ∧
        imaginarySize ν = parameterSize S (fun i => (Λ (b i)).im)

/-- A choice of the two size functions with their common normalization. -/
structure AdelicSpectralNorms (D : AdelicTwist F G) where
  realSize : CanonicalInfinitesimalCharacter F G D.smooth → ℝ
  imaginarySize : CanonicalInfinitesimalCharacter F G D.smooth → ℝ
  spec : D.IsSpectralNormPair realSize imaginarySize

end Langlands.Stabilization.Spectral
