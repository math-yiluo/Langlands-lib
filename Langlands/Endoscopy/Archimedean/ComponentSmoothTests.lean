import Langlands.Endoscopy.Archimedean.KSpaceCompactImage
import Langlands.Endoscopy.Archimedean.TraceOccurrence

/-! # The same test functions in the orbital and representation charts -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.RealReductive
open scoped CategoryTheory.MonObj Manifold ContDiff
namespace Langlands.Endoscopy.Archimedean.CompactTransfer.Real
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open GeometricTransfer SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe d

/-- Use the maximal compact subgroup from a real reductive realization
of the rational points as the choice for the orbital component. -/
def cartanChoice {G : GroupScheme (Spec (CommRingCat.of ℝ))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    (R : RealReductiveGroup 𝔸 (rationalPoints G)) : Choice G where
  K := R.maximalCompact
  compact := R.isMaximalCompact.1
  maximal _ h hK := R.isMaximalCompact.2 _ hK h

/-- Compare the two test structures for an arbitrary orbital component.
The pointwise functions agree, including their two compact actions. -/
def ComponentSmoothTestsStatement : Prop :=
  ∀ {G : GroupScheme (Spec (CommRingCat.of ℝ))} {α : G ≅ G} (c : KOrbital.Component α),
    letI := c.affine
    letI := c.finiteType
    letI := c.norm
    letI := c.normedSpace
    letI := rationalPoint_t2Space ℝ G
    ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
      [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
      (R : RealReductiveGroup 𝔸 (rationalPoints G)),
      FiniteDimensional ℝ c.V ∧ (rationalTwist α).IsTopological ∧
      ∀ (ht : (rationalTwist α).IsTopological) (base : rationalPoints G),
        let A := Tests.smooth R (rationalTwist α) ht base
        let B := component c (cartanChoice R)
        A = B ∧ ∃! e : A.test ≃ₗ[ℂ] B.test, ∀ f, (e f).val = f.val

end Langlands.Endoscopy.Archimedean.CompactTransfer.Real
