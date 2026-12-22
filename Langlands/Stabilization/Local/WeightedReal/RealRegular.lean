import Langlands.Stabilization.Local.WeightedReal.RealEquisingular

/-! # Regular orbital integrals in the real equisingular space -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff Topology
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {α : G ≅ G} {β : M ≅ M}

/-- Indices strongly regular in the Levi and in the ambient twisted space. -/
def realAmbientRegular (L : MW.LeviSpace α) : Set (Regular L.origin.actM) :=
  {p | Nonempty (RegularModel α (rationalPoints.map L.m p.val * L.origin.z))}

/-- Span of the continuous functionals given by regular orbital integrals
with indices in `S`, in the measure frame used by `D`. -/
def realRegularSpan [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (rationalPoints M)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints M)]
    (D : SourceData β) (h : Transfer.Archimedean.OrbitalStatement.{0}) (S : Set (Regular β)) :
    Submodule ℂ ((realArchOrbital V D h).Q →L[ℂ] ℂ) :=
  Submodule.span ℂ {δ | ∃ p ∈ S, δ.toLinearMap = (realArchOrbital V D h).tests.eval p}

/-- Real regular orbital tests define continuous geometric distributions.
The common strongly regular ones lie in the equisingular space of MW V.1.3. -/
def RealRegularStatement : Prop :=
  (∀ (h : Transfer.Archimedean.OrbitalStatement.{0})
    (M : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom] (β : M ≅ M)
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (rationalPoints M)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints M)]
    (D : SourceData β),
    letI := Langlands.AlgebraicGeometry.PointTopology.rationalPoint_t2Space ℝ M
    let A := realArchOrbital V D h
    (RealInvariantQuotientStatement →
      (∀ p : Regular β, OrbitalDensityStatement.{0,0,0,0,0} V (rationalPoints M) _ (D.orbit p).ν
        (cosetOrbit (rationalTwist β) p.val le_rfl)
        (weightedOrbit (rationalTwist β) p.val le_rfl D.ω (fun _ => 1))) →
      ∀ p : Regular β, ∃! δ : A.Q →L[ℂ] ℂ, δ.toLinearMap = A.tests.eval p) ∧
    (∀ (p : Regular β) (δ : A.Q →L[ℂ] ℂ), δ.toLinearMap = A.tests.eval p →
      δ ∈ A.supported (realOrbit β p.val) ∧ δ ∈ realGeomAt V D h p.val) ∧
    ∀ S, realRegularSpan V D h S ≤ realGeom V D h) ∧
  ∀ (G : GroupScheme (Spec (CommRingCat.of ℝ))) (α : G ≅ G) (L : MW.LeviSpace α),
    FiniteGeometricOuterOrder L.origin.actM →
    (∀ p ∈ realAmbientRegular L, realEquisingular L p.val) ∧
    ∀ [IsAffine L.M.X.left] [LocallyOfFiniteType L.M.X.hom] [IsAffineHom L.M.X.hom]
      (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [ChartedSpace V (rationalPoints L.M)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints L.M)]
      (D : SourceData L.origin.actM) (h : Transfer.Archimedean.OrbitalStatement.{0}),
      realRegularSpan V D h (realAmbientRegular L) ≤ realEquisingularGeom L V D h

end Langlands.Stabilization.Local.WeightedReal
