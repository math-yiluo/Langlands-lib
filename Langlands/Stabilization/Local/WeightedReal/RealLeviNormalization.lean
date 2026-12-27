import Langlands.Stabilization.Local.WeightedReal.RealNormalization
import Langlands.Endoscopy.GeometricTransfer.KSupport

/-! # The real Levi quotient and its equisingular dual in component coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer
open scoped CategoryTheory.MonObj Manifold ContDiff
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance] KOrbital.Component.norm KOrbital.Component.normedSpace

/-- Change from the full centralizer quotient to the neutral normalization
of an actual Levi component, including the pullback on continuous duals. -/
def RealLeviNormalizationStatement : Prop :=
  ∀ (h : Transfer.Archimedean.OrbitalStatement.{0})
    (G : GroupScheme (Spec (CommRingCat.of ℝ))) (α : G ≅ G) (L : MW.LeviSpace α)
    (C : KOrbital.Component L.origin.actM) [FiniteDimensional ℝ C.V],
    letI := C.affine
    letI := C.affineHom
    letI := C.finiteType
    letI := C.charts
    letI := C.lie
    let A := realArchOrbital C.V C.D h
    let B := C.orbital
    ∃ (e : A.Q ≃L[ℂ] B.Q) (d : (B.Q →L[ℂ] ℂ) ≃ₗ[ℂ] (A.Q →L[ℂ] ℂ)),
      (∀ f, e (A.proj f) = B.proj f) ∧
      (∀ (p : Regular L.origin.actM) y,
        B.tests.eval p (e y) = realNormalization C.D C.M p * A.tests.eval p y) ∧
      (∀ ε y, d ε y = ε (e y)) ∧
      (∀ (ε : B.Q →L[ℂ] ℂ) (s : rationalPoints L.M),
        d ε ∈ realGeomAt C.V C.D h s ↔ ε ∈ C.geomOver (realOrbit L.origin.actM s)) ∧
      (⨆ s : {s // realEquisingular L s},
        C.geomOver (realOrbit L.origin.actM s.val)).map d.toLinearMap =
          realEquisingularGeom L C.V C.D h ∧
      ∀ S : Set (Regular L.origin.actM),
        (Submodule.span ℂ {ε : B.Q →L[ℂ] ℂ | ∃ p ∈ S, ε.toLinearMap = B.tests.eval p}).map
          d.toLinearMap = realRegularSpan C.V C.D h S

#check RealLeviNormalizationStatement

end Langlands.Stabilization.Local.WeightedReal
