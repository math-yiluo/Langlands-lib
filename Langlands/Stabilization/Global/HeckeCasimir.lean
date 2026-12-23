import Langlands.Stabilization.Spectral.CasimirRadius
import Langlands.Stabilization.Global.HeckeRadius
import Langlands.TraceFormula.TwistedDiscrete.HeightConcentration

/-! # Signed Casimir bounds for the canonical discrete spectrum -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct
open Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Algebra.HarishChandra Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Spectral

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {m : ℕ} {K : Subgroup (InfiniteAdelicGroupPoints F G)}

/-- The signed squares come from a Casimir with real nonnegative inverse
form in every cocharacter basis allowed by the spectral normalization. -/
def AdelicTwist.HasCartanCasimir (D : AdelicTwist F G)
    (Z : Fin m → smoothModel F D.dim) (J : Finset (Fin m)) : Prop :=
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := smoothChartedSpace F G D.smooth
  letI := smoothLieGroup F G D.smooth
  letI : LieGroup 𝓘(ℝ, smoothModel F D.dim) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  let L := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, smoothModel F D.dim) (InfiniteAdelicGroupPoints F G)
  letI : FiniteDimensional ℂ L := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] smoothModel F D.dim))
  ∀ (H : LieSubalgebra ℂ L) (n : ℕ) (b : Module.Basis (Fin n) ℂ H),
    IsSplitCartan H →
    (∀ i v, IsCocharacterDirection (G := G) v
      (complexifiedTangentCoordinates F D.smooth (b i).val v)) →
    ∃ B : CartanCasimir H, B.element.val = signedSquares D.smooth Z J ∧ B.Nonnegative b

theorem AdelicSpectralNorms.signedValue_bound {D : AdelicTwist F G} (N : AdelicSpectralNorms D)
    {Z : Fin m → smoothModel F D.dim} {J : Finset (Fin m)} (hZ : AdaptedFrame D.smooth K Z J)
    (hB : D.HasCartanCasimir Z J) (t : ℝ) :
    ∃ C : ℝ, ∀ ν, N.imaginarySize ν = t → -C ≤ (hZ.signedValue ν).re := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G D.smooth
  let := smoothLieGroup F G D.smooth
  let : LieGroup 𝓘(ℝ, smoothModel F D.dim) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  let L := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, smoothModel F D.dim) (InfiniteAdelicGroupPoints F G)
  let : FiniteDimensional ℂ L := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] smoothModel F D.dim))
  obtain ⟨H, n, b, S, hH, hb, hN⟩ := N.spec
  obtain ⟨B, he, hp⟩ := hB H n b hH hb
  obtain ⟨C, hC⟩ := B.lower_bound b hH hp S t
  refine ⟨C, ?_⟩
  intro ν ht
  obtain ⟨Λ, hΛ⟩ := (hN ν).1
  have hν := hC ν Λ hΛ (((hN ν).2 Λ hΛ).2.symm.trans ht)
  have eq : B.element = ⟨signedSquares D.smooth Z J, hZ.2.2⟩ := Subtype.ext he
  rw [eq] at hν
  exact hν

end Langlands.Stabilization.Spectral

namespace Langlands.Stabilization.Global.HeckeDiscrete

open Spectral

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] (D : HeckeDiscrete X)

/-- Common spectral normalization, a compatible frame and localization
of discrete eigenvectors for its projection to norm one. -/
structure SpectralFrame where
  common : D.CommonNorms
  m : ℕ
  Z : Fin m → smoothModel F D.atInfinity.1.dim
  J : Finset (Fin m)
  adapted : AdaptedFrame D.atInfinity.1.smooth X.D.K Z J
  casimir : D.atInfinity.1.HasCartanCasimir Z J
  mass : CanonicalHalfMass D.reductive D.atInfinity.1.smooth Z

namespace SpectralFrame

variable {D} (A : D.SpectralFrame)

def spectrum : CountedDiscreteSpectrum D.atInfinity.1.smooth
    (canonicalL2RightAction F X.G centralSplitTorusCharacter D.reductive) :=
  A.adapted.canonicalSpectrum X.D.compact A.mass

theorem spectralBound {Q : Type*} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q) (b : X.D.Bound) :
    D.HasSpectralBound A.spectrum (D.parts q t c) b :=
  D.hasSpectralBound_of_radius q t c A.common A.spectrum A.adapted
    (A.adapted.canonicalSpectrum_X X.D.compact A.mass)
    (D.atInfinity.2.signedValue_bound A.adapted A.casimir t) b

end SpectralFrame

end Langlands.Stabilization.Global.HeckeDiscrete
