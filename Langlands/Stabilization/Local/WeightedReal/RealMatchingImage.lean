import Langlands.Stabilization.Local.WeightedReal.CharacterMatching
import Langlands.Stabilization.Local.WeightedReal.CharacterExpansion
import Langlands.Stabilization.Local.WeightedReal.AuxiliaryGeometricProjection

/-! # A real geometric image defined by the matching equations -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff Topology
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Invariance of a space of forms under the transpose of every geometric
character multiplier in the chosen real chart. -/
def GeometricMultiplierInvariant (h : Transfer.Archimedean.OrbitalStatement.{0})
    (X : SmoothGroup ℝ) (D : SourceData X.α)
    (M : Submodule ℂ ((realArchOrbital X.V D h).Q →L[ℂ] ℂ)) : Prop :=
  let A := realArchOrbital X.V D h
  ∀ (χ : rationalPoints X.G →* ℂˣ), IsGeometricMultiplier X.α χ →
    ∀ (hm : ContMDiff 𝓘(ℝ, X.V) 𝓘(ℝ, ℂ) ∞ (fun x => (χ x : ℂ))),
      ∀ ξ ∈ M, ∃ ξ' ∈ M, ∀ f, ξ' (A.proj f) = ξ (A.proj (smoothTestMul X.V hm f))

/-- Pairing against all matching tests. The auxiliary distribution acts on
any compact test agreeing with the auxiliary test near its supporting orbits. -/
def RealDualMatches (h : Transfer.Archimedean.OrbitalStatement.{0})
    (X : SmoothGroup ℝ) (Y : SmoothTarget ℝ) (N : NormData X.α Y.θ)
    (D : SourceData X.α) (b : N.Pairs Y.E → ℂˣ)
    (ξ : (realArchOrbital X.V D h).Q →L[ℂ] ℂ)
    (δ : (realArchOrbital Y.J.V (auxiliarySource Y.S) h).Q →L[ℂ] ℂ) : Prop :=
  let B := realArchOrbital Y.J.V (auxiliarySource Y.S) h
  ∀ (f : X.tests) (g : Y.tests), Matches N D Y.S b f g →
    ∀ R : Set (rationalPoints Y.J.G), R.Finite →
    δ ∈ B.supported (⋃ y ∈ R, realOrbit Y.J.α y) → ∀ u : Y.J.tests,
    (∀ x ∈ ⋃ y ∈ R, realOrbit Y.J.α y, u.val =ᶠ[𝓝 x] g.val) →
    ξ ((realArchOrbital X.V D h).proj f) = δ (B.proj u)

/-- The span of the geometric forms paired with the stable geometric part
of `M` through the real matching equations. -/
def realMatchingImage (h : Transfer.Archimedean.OrbitalStatement.{0})
    (X : SmoothGroup ℝ) (Y : SmoothTarget ℝ) (N : NormData X.α Y.θ)
    (D : SourceData X.α) (b : N.Pairs Y.E → ℂˣ)
    (M : Submodule ℂ ((realArchOrbital Y.J.V (auxiliarySource Y.S) h).Q →L[ℂ] ℂ)) :
    Submodule ℂ ((realArchOrbital X.V D h).Q →L[ℂ] ℂ) :=
  let E := auxiliarySource Y.S
  Submodule.span ℂ {ξ | ξ ∈ realGeom X.V D h ∧
    ∃ δ ∈ M ⊓ realGeom Y.J.V E h ⊓ regularStableDual Y.J.V E h,
      RealDualMatches h X Y N D b ξ δ}

set_option maxHeartbeats 2200000 in
/-- A single stable witness suffices, and the image inherits multiplier
invariance. The equivalent integral test uses the auxiliary central character. -/
def RealMatchingImageStatement : Prop :=
  ∀ (h : Transfer.Archimedean.OrbitalStatement.{0})
    (X : SmoothGroup ℝ) (Y : SmoothTarget ℝ) (N : NormData X.α Y.θ)
    (D : SourceData X.α) (b : N.Pairs Y.E → ℂˣ),
    let E := auxiliarySource Y.S
    let A := realArchOrbital X.V D h
    let B := realArchOrbital Y.J.V E h
    let L := fun c : rationalPoints Y.E.C.toGrp =>
      ArchIntegrals.Central.pull Y.J.V
        (⟨Y.E.includeCenter c, Y.E.central _ c⟩ : centralPoints Y.J.G)
    (∀ M : Submodule ℂ (B.Q →L[ℂ] ℂ),
      let I := realMatchingImage h X Y N D b M
      (∀ ξ, ξ ∈ I ↔ ξ ∈ realGeom X.V D h ∧
        ∃ δ ∈ M ⊓ realGeom Y.J.V E h ⊓ regularStableDual Y.J.V E h,
          RealDualMatches h X Y N D b ξ δ) ∧
      (GeometricMultiplierInvariant h Y.J E M → GeometricMultiplierInvariant h X D I)) ∧
    (Transfer.Archimedean.CentralAverageStatement.{0} →
      ∀ (dc : Measure (rationalPoints Y.E.C.toGrp)) [dc.IsHaarMeasure]
        (ξ : A.Q →L[ℂ] ℂ) (δ : B.Q →L[ℂ] ℂ), δ ∈ realGeom Y.J.V E h →
      (RealDualMatches h X Y N D b ξ δ ↔
        ∀ (f : X.tests) (g : Y.tests), Matches N D Y.S b f g →
          ∀ u : Y.J.tests,
            (∀ y, g.val y = ∫ c, (Y.S.χ c : ℂ) * u.val (Y.E.includeCenter c * y) ∂dc) →
            Integrable (fun c => (Y.S.χ c : ℂ) * δ (B.proj (L c u))) dc ∧
            ξ (A.proj f) = ∫ c, (Y.S.χ c : ℂ) * δ (B.proj (L c u)) ∂dc))

#check GeometricMultiplierInvariant
#check RealDualMatches
#check realMatchingImage
#check RealMatchingImageStatement

end Langlands.Stabilization.Local.WeightedReal
