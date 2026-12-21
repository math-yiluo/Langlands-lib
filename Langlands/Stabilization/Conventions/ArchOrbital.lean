import Langlands.Stabilization.Conventions.WeylComparison
import Langlands.Endoscopy.Transfer.ArchimedeanMatching
import Langlands.Endoscopy.SimultaneousTransfer.SchemeCentralizer

/-! # Centralizers and the archimedean discriminant convention -/

noncomputable section

set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Manifold ENNReal

namespace Langlands.Stabilization.Conventions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.Transfer.Archimedean
open Analysis HarmonicAnalysis QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- The full moving discriminant in the archimedean absolute value. -/
def archRoot {F : Type u} [RCLike F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (α : G ≅ G) (p : rationalPoints G) : ℝ :=
  Real.sqrt (absF (chartDiscriminant α p))

/-- Restore the moving torus before comparing the two orbital normalizations.
The intermediate quotient is measured by counting rational components. -/
def ArchOrbitalStatement : Prop :=
  ∀ (F : Type u) [RCLike F] (G H J : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType J.X.hom]
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ChartedSpace V (rationalPoints G)] (α : G ≅ G) (θ : H ≅ H) (φ : J ≅ J)
    (N : NormData α θ) (D : SourceData α) (E : Auxiliary θ φ),
    let d := Real.sqrt (absF N.det)
    0 < d ∧
    (GeometricallyInner α → N.det = 1 ∧ d = 1) ∧
    (∀ δ : Regular φ, 0 < targetRoot δ ∧ targetRoot δ = archRoot φ δ.val) ∧
    (∀ p : Regular α, 0 < sourceRoot N p ∧ d * sourceRoot N p = archRoot α p.val) ∧
    ∀ M : ∀ p : Regular α, RegularModel α p.val,
    let Z := fun p : Regular α => (rationalTwist α).centralizer p.val
    let U := fun p => neutralPoints (M p).i
    let h : ∀ p, U p ≤ Z p := fun p =>
      (schemeCentralizer G α p.val (M p).Z (M p).i (M p).represents).2.1
    let k := fun p => componentIndex (U p) (Z p)
    ∀ m : ∀ p, OrbitMeasure D.dg (U p),
    (∀ p, Nonempty (Components (h p) (m p) (D.orbit p))) →
    ∀ f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G),
    let I := fun p : Regular α => (archRoot α p.val : ℂ) *
      orbital (rationalTwist α) p.val (h p) (m p) D.ω f.val
    (∀ p, k p = Nat.card (IdentityComponent.RationalComponentQuotient (M p).Z) ∧
      (GeometricallyInner α → k p = 1) ∧
      (m p).ν.map (leftQuotientProjection (h p)) = (k p : ℝ≥0∞) • (D.orbit p).ν ∧
      (¬ Z p ≤ D.ω.ker → I p = 0) ∧
      (k p : ℂ)⁻¹ * I p = (d : ℂ) * (sourceRoot N p * sourceOrbital D p f)) ∧
    ∀ (b : N.Pairs E → ℂˣ) (δ : Regular φ) (R : N.Representatives E δ),
      (targetRoot δ : ℂ) * transferSum N D b δ R f =
        ∑ p ∈ R.reps, (N.extend E b δ p.val / (d : ℂ)) * ((k p : ℂ)⁻¹ * I p)

end Langlands.Stabilization.Conventions
