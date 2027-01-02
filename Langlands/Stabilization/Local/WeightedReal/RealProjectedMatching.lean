import Langlands.Stabilization.Local.WeightedReal.RealAuxiliaryImage
import Langlands.Endoscopy.Transfer.CentralNorm

/-! # A central projection of a pair of matching real distributions -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean ArchIntegrals
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The common central translations on the source and the fibre product
preserve the factor and the full stabilizer measures. -/
def RealLinkedCentres (X Y : SmoothTarget ℝ) (N : NormData X.J.α Y.θ)
    (b : N.Pairs Y.E → ℂˣ) {H : GroupScheme (Spec (CommRingCat.of ℝ))}
    {θ : H ≅ H} (E : Auxiliary θ Y.J.α) (S : StableData E)
    (e : rationalPoints E.C.toGrp ≃ᵐ rationalPoints X.E.C.toGrp) : Prop :=
  ∀ d : rationalPoints E.C.toGrp,
    let z : centralPoints X.J.G := ⟨X.E.includeCenter (e d), X.E.central _ (e d)⟩
    let w : centralPoints Y.J.G := ⟨E.includeCenter d, E.central _ d⟩
    X.S.χ (e d) = S.χ d ∧ Transfer.CentralNorm.Linked N Y.E z w ∧
      Central.Aligned X.S.toMeasures z ∧ Central.Aligned Y.S.toMeasures w ∧
      ∀ x y : N.Pairs Y.E,
        y.val = (CentralTranslation.regular Y.J.α w x.val.1, z.val * x.val.2) → b y = b x

set_option maxHeartbeats 3600000 in
/-- MW V.2.1 (1), the evaluation of a projected matching form by first
projecting the endoscopic witness along the common central torus. -/
def RealProjectedMatchingStatement : Prop :=
  Transfer.Archimedean.CentralAverageStatement.{0} →
  ∀ (h : Transfer.Archimedean.OrbitalStatement.{0}) (X Y : SmoothTarget ℝ)
    (N : NormData X.J.α Y.θ) (b : N.Pairs Y.E → ℂˣ)
    (H : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine H.X.left]
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom] (θ : H ≅ H)
    (E : Auxiliary θ Y.J.α) (S : StableData E), IsClosedSubgroup (E.i ≫ Y.E.π) →
    ∀ (dx : Measure (rationalPoints X.E.C.toGrp)) [dx.IsHaarMeasure]
      (dc : Measure (rationalPoints Y.E.C.toGrp)) [dc.IsHaarMeasure]
      (dd : Measure (rationalPoints E.C.toGrp)) [dd.IsHaarMeasure]
      (e : rationalPoints E.C.toGrp ≃ᵐ rationalPoints X.E.C.toGrp),
    MeasurePreserving e dd dx → RealLinkedCentres X Y N b E S e →
    let Z : SmoothTarget ℝ := { H, θ, J := Y.J, E, S }
    let A := realArchOrbital X.J.V (auxiliarySource X.S) h
    let B := realArchOrbital Y.J.V (auxiliarySource Y.S) h
    let B' := realArchOrbital Y.J.V (auxiliarySource S) h
    let P := upstairs X.S X.J.V (stable_converges X.S X.J.V h)
    let Q := upstairs S Y.J.V (stable_converges S Y.J.V h)
    let i := fun c => (⟨Y.E.includeCenter c, Y.E.central _ c⟩ : centralPoints Y.J.G)
    ∀ (ξ : A.Q →L[ℂ] ℂ) (δ : B.Q →L[ℂ] ℂ) (ε : B'.Q →L[ℂ] ℂ),
      ξ ∈ realGeom X.J.V (auxiliarySource X.S) h →
      δ ∈ realGeom Y.J.V (auxiliarySource Y.S) h →
      RealDualMatches h X.J Y N (auxiliarySource X.S) b ξ δ →
      (∀ u : Y.J.tests, ε (B'.proj u) = δ (B.proj u)) →
    ∀ (ρ : P.Q →L[ℂ] ℂ) (σ : Q.Q →L[ℂ] ℂ),
      RealAuxiliaryProjects h X ξ ρ → RealAuxiliaryProjects h Z ε σ →
    ∀ (f : X.J.tests) (u : Y.J.tests) (v : P.tests.Test) (g : (aux Y.S Y.J.V).tests)
      (k : Q.tests.Test),
      (∀ x, v.val x = ∫ a, (X.S.χ a : ℂ) * f.val (X.E.includeCenter a * x) ∂dx) →
      (∀ y, g.val y = ∫ c, (Y.S.χ c : ℂ) * u.val (Y.E.includeCenter c * y) ∂dc) →
      (∀ y, k.val y = ∫ d, (S.χ d : ℂ) * u.val (E.includeCenter d * y) ∂dd) →
      Matches N (auxiliarySource X.S) Y.S b f (toAux Y.S Y.J.V g) →
      let F := fun c => (Y.S.χ c : ℂ) * σ (Q.proj (Central.pullAux S Y.J.V (i c) k))
      Integrable F dc ∧ ρ (P.proj v) = ∫ c, F c ∂dc

#check RealLinkedCentres
#check RealProjectedMatchingStatement

end Langlands.Stabilization.Local.WeightedReal
