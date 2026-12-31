import Langlands.Stabilization.Local.WeightedReal.RealMatchingImage
import Langlands.Stabilization.Local.WeightedReal.RealCentralTranslation
import Langlands.Endoscopy.Transfer.CentralNorm

/-! # Linked central translations on the real matching image -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open ArchIntegrals.Central (Aligned pull Compatible)
open CentralTranslation (regular)
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The action of the transpose of forward central pullback preserves `M`. -/
def RealTranslationInvariant (h : Transfer.Archimedean.OrbitalStatement.{0})
    (X : SmoothGroup ℝ) (D : SourceData X.α) (z : centralPoints X.G)
    (M : Submodule ℂ ((realArchOrbital X.V D h).Q →L[ℂ] ℂ)) : Prop :=
  let A := realArchOrbital X.V D h
  ∀ ξ ∈ M, ∃ ξ' ∈ M, ∀ f, ξ' (A.proj f) = ξ (A.proj (pull X.V z f))

set_option maxHeartbeats 2600000 in
/-- The central translation calculation for MW V.2.1 (7), including the
scalar on an individual witness and the case of no rational pairs. -/
def RealMatchingTranslationStatement : Prop :=
  ∀ (h : Transfer.Archimedean.OrbitalStatement.{0})
    (X : SmoothGroup ℝ) (Y : SmoothTarget ℝ) (N : NormData X.α Y.θ)
    (D : SourceData X.α) (b : N.Pairs Y.E → ℂˣ),
    let E := auxiliarySource Y.S
    let A := realArchOrbital X.V D h
    let B := realArchOrbital Y.J.V E h
    (CompatibleMeasures N D Y.S → IsEmpty (N.Pairs Y.E) →
      ∀ M, realMatchingImage h X Y N D b M = ⊥) ∧
    ∀ (z : centralPoints X.G) (w : centralPoints Y.J.G),
      Transfer.CentralNorm.Linked N Y.E z w →
      Aligned D.toMeasures z → Aligned Y.S.toMeasures w →
      (∀ x y r s : N.Pairs Y.E,
        y.val = (regular Y.J.α w x.val.1, z.val * x.val.2) →
        s.val = (regular Y.J.α w r.val.1, z.val * r.val.2) →
        b y * (b s)⁻¹ = b x * (b r)⁻¹) →
      ∃! a : ℂˣ, Compatible N b z w a ∧ (IsEmpty (N.Pairs Y.E) → a = 1) ∧
        (∀ (ξ ξ' : A.Q →L[ℂ] ℂ) (δ δ' : B.Q →L[ℂ] ℂ),
          δ ∈ realGeom Y.J.V E h → RealDualMatches h X Y N D b ξ δ →
          (∀ f, ξ' (A.proj f) = ξ (A.proj (pull X.V z f))) →
          (∀ u, δ' (B.proj u) = δ (B.proj (pull Y.J.V w u))) →
          RealDualMatches h X Y N D b ξ' ((a⁻¹ : ℂˣ).val • δ')) ∧
        ∀ M, RealTranslationInvariant h Y.J E w M →
          RealTranslationInvariant h X D z (realMatchingImage h X Y N D b M)

#check RealTranslationInvariant
#check RealMatchingTranslationStatement

end Langlands.Stabilization.Local.WeightedReal
