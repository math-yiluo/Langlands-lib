import Langlands.Stabilization.Singular.TameTransport
import Langlands.Stabilization.Singular.IntegralJordan
import Langlands.Stabilization.Singular.TameRoot
import Langlands.Stabilization.Singular.NeutralTangent
import Langlands.GroupScheme.SemisimplePointCentralizerReductive

/-! # Good reduction of semisimple centralizers and integral transport -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Stabilization.Singular
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois.Separable Endoscopy.Weighted
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u

/-- The integral semisimple point and root hypotheses of Proposition 7.1.
The torus containing the geometric point need only be split over the separable closure. -/
def IsGoodIntegralPoint {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (M : IntegralModel ↥𝒪[F] F G) (g : rationalPoints G) : Prop :=
  g ∈ M.integralPoints ∧ SemisimplePoint.IsSemisimple g ∧
  letI : IsAffineHom (baseChanged F (SeparableClosure F) G).X.hom := by
    change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F (SeparableClosure F)))
    infer_instance
  letI : NontriviallyNormedField (SeparableClosure F) := sepClosureNormedField F
  ∃ T : CommGroupScheme (Spec (CommRingCat.of (SeparableClosure F))), IsSplitTorus T.toGrp ∧
    ∃ l : T.toGrp ⟶ baseChanged F (SeparableClosure F) G, IsClosedSubgroup l ∧
    ∃ t : rationalPoints T.toGrp, rationalPoints.map l t = rationalExtend F (SeparableClosure F) G g ∧
      RootUnitCondition l t

/-- Existence of the reductive neutral centralizer, a compatible reductive model,
and a test for conjugating into the integral subgroup modulo the neutral centralizer. -/
def GoodReductionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (M : IntegralModel ↥𝒪[F] F G), IsReductive M.group →
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    ∀ g : rationalPoints G, IsGoodIntegralPoint M g →
    (∃ (D : GroupScheme (Spec (CommRingCat.of F))) (i : D ⟶ G),
      IsConnectedReductive D ∧ IsClosedSubgroup i ∧ IsNeutralRepresentative (G.pointCentralizer g) i) ∧
    ∀ (D : GroupScheme (Spec (CommRingCat.of F))) (i : D ⟶ G),
    IsConnectedReductive D → IsClosedSubgroup i → IsNeutralRepresentative (G.pointCentralizer g) i →
    let A := CommAlgCat.of F (SeparableClosure F)
    let j := D.affinePointsTarget i A
    let r := (GaloisPoint.extend F (SeparableClosure F) G).comp
      (rationalCoeffEquiv F G).toMonoidHom
    (∃ (N : IntegralModel ↥𝒪[F] F D) (e : N.Hom M i),
      IsReductive N.group ∧ IsClosedSubgroup e.hom ∧
      N.integralPoints = M.integralPoints.comap (rationalPoints.map i) ∧
      unramifiedUnit N = (unramifiedUnit M).comap j) ∧
    ∀ x : G.affinePoints A, x⁻¹ * r g * x ∈ M.integralPoints.map r →
      ((∀ σ : SeparableClosure F ≃ₐ[F] SeparableClosure F, (σ • x) * x⁻¹ ∈ j.range) ↔
        ∃ d : D.affinePoints A, ∃ k ∈ M.integralPoints, x = j d * r k)

end Langlands.Stabilization.Singular
