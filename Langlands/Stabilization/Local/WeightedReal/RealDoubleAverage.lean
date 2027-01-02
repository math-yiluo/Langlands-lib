import Langlands.Stabilization.Local.WeightedReal.RealAuxiliaryImage

/-! # Interchanging two auxiliary central averages over the reals -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean ArchIntegrals
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The forward average, with character rather than inverse character in the integral. -/
def IsRealCentralAverage (Y : SmoothTarget ℝ) (dc : Measure (rationalPoints Y.E.C.toGrp))
    (f : Y.J.tests) (g : (aux Y.S Y.J.V).tests) : Prop :=
  ∀ y, g.val y = ∫ c, (Y.S.χ c : ℂ) * f.val (Y.E.includeCenter c * y) ∂dc

set_option maxHeartbeats 3500000 in
/-- The two central integrations in MW V.2.1 (1), in the common upstairs chart.
The second torus embeds as a closed subgroup after division by the first. -/
def RealDoubleAverageStatement : Prop :=
  Transfer.Archimedean.CentralAverageStatement.{0} →
  ∀ (h : Transfer.Archimedean.OrbitalStatement.{0}) (Y : SmoothTarget ℝ)
    (H : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine H.X.left]
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom] (θ : H ≅ H)
    (E : Auxiliary θ Y.J.α) (S : StableData E), IsClosedSubgroup (E.i ≫ Y.E.π) →
    ∀ (dc : Measure (rationalPoints Y.E.C.toGrp)) [dc.IsHaarMeasure]
      (dd : Measure (rationalPoints E.C.toGrp)) [dd.IsHaarMeasure],
      let Z : SmoothTarget ℝ := { H, θ, J := Y.J, E, S }
      let A := realArchOrbital Y.J.V (auxiliarySource Y.S) h
      let A' := realArchOrbital Y.J.V (auxiliarySource S) h
      let B := upstairs Y.S Y.J.V (stable_converges Y.S Y.J.V h)
      let B' := upstairs S Y.J.V (stable_converges S Y.J.V h)
      let i := fun c => (⟨Y.E.includeCenter c, Y.E.central _ c⟩ : centralPoints Y.J.G)
      let j := fun d => (⟨E.includeCenter d, E.central _ d⟩ : centralPoints Y.J.G)
      ∀ (δ : A.Q →L[ℂ] ℂ), δ ∈ realGeom Y.J.V (auxiliarySource Y.S) h →
      ∀ f : Y.J.tests,
      let F := fun p : rationalPoints Y.E.C.toGrp × rationalPoints E.C.toGrp =>
        (Y.S.χ p.1 : ℂ) * (S.χ p.2 : ℂ) *
          δ (A.proj (Central.pull Y.J.V (i p.1 * j p.2) f))
      Integrable F (dc.prod dd) ∧
      ∀ (ε : A'.Q →L[ℂ] ℂ), (∀ u : Y.J.tests, ε (A'.proj u) = δ (A.proj u)) →
      ∀ (ρ : B.Q →L[ℂ] ℂ) (σ : B'.Q →L[ℂ] ℂ),
        RealAuxiliaryProjects h Y δ ρ → RealAuxiliaryProjects h Z ε σ →
      ∀ (g : B.tests.Test) (k : B'.tests.Test),
        IsRealCentralAverage Y dc f g → IsRealCentralAverage Z dd f k →
        let U := fun d => (S.χ d : ℂ) * ρ (B.proj (Central.pullAux Y.S Y.J.V (j d) g))
        let V := fun c => (Y.S.χ c : ℂ) * σ (B'.proj (Central.pullAux S Y.J.V (i c) k))
        Integrable U dd ∧ Integrable V dc ∧
          (∫ d, U d ∂dd) = ∫ p, F p ∂dc.prod dd ∧
          (∫ c, V c ∂dc) = ∫ p, F p ∂dc.prod dd

#check IsRealCentralAverage
#check RealDoubleAverageStatement

end Langlands.Stabilization.Local.WeightedReal
