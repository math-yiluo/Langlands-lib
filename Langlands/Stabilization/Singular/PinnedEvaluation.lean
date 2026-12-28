import Langlands.Stabilization.Singular.TorusCoordinates
import Langlands.Endoscopy.Weighted.LiePinnedWeights
import Langlands.Endoscopy.Weighted.LieConjugatedCoordinates

/-! # The geometric point map of the pinned torus and matching on the center -/

noncomputable section
open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Singular
open GroupScheme GroupScheme.TorusPointsTensorGalois Endoscopy.Weighted GeometricLie
open Endoscopy.ConnectedCentreDatum LieTorusTwist LieLatticePoints
set_option autoImplicit false
set_option maxHeartbeats 900000

/-- The character values at a point of the split pinning torus determine
its image in the ambient group. -/
def IsPinnedEvaluation {F K : Type} [Field F] [Field K] [Algebra F K]
    (M : DiagramPinned F K) (P : (Multiplicative M.datum.X →* Kˣ) →* Points K M.group) : Prop :=
  ∀ p, ∃ t : Lie.AffinePoints M.pin.toSplitPinning.torus.toGrp K,
    P p = M.includePoint t ∧ ∀ χ : M.datum.X, Lie.characterValue χ t = p (ofAdd χ)

/-- Canonical pinned torus coordinates. Geometric conjugation realizes
these coordinates on any maximal torus and gives equality on the root kernel. -/
def PinnedEvaluationStatement : Prop :=
  ∀ (F K : Type) [Field F] [Field K] [Algebra F K] [IsSepClosure F K] [IsGalois F K]
    (M : DiagramPinned F K), IsConnectedReductive M.group → M.RationalChamber →
    IsMaximalTorus M.pin.inclusion →
    (∃! P, IsPinnedEvaluation M P) ∧
    ∀ P, IsPinnedEvaluation M P →
    Function.Injective P ∧ P.range = (affinePointsTarget M.pin.torus.toGrp M.pin.inclusion
      (CommAlgCat.of F K)).range ∧
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ M.group),
    IsMaximalTorus i →
    ∃ (g : Points K M.group) (c : baseChanged F K T ≅ baseChanged F K M.pin.torus)
      (A : LieGeometricCoordinates M T),
    ConjugatesTori K i M.pin.inclusion g c ∧ (∀ y, A.ident y ≫ c.hom = y) ∧
    ∀ (E : Type) [Field E] [Algebra F E] [IsGalois F E] [Algebra E K] [IsScalarTower F E K]
      (h : IsSplitTorus (baseChanged F E T).toGrp)
      (hp : IsSplitTorus (baseChanged F E M.pin.torus).toGrp),
      let U := A.twist h hp
      let π := galoisMap F E K
      let chart := U.chart T (lieSplitOver T h K) (extendIdentification T h (A.finiteIdent h) K)
      let pin := P.comp (coords π K U.pinned.weights).toMonoidHom
      (∀ (τ : K ≃ₐ[F] K) p, pin (τ • p) = τ • pin p) ∧
      ∀ p : LieLatticePoints π K U.pinned.weights,
        let t := chart.symm ((coords π K U.weights).symm (coords π K U.pinned.weights p))
        let v := affinePointsTarget T.toGrp i (CommAlgCat.of F K) t
        pin p = g * v * g⁻¹ ∧
        ((∀ q : Q M.datum, coords π K U.pinned.weights p (ofAdd q.val) = 1) →
          pin p ∈ Subgroup.center (Points K M.group) ∧ v = pin p)

end Langlands.Stabilization.Singular
