import Langlands.Endoscopy.Weighted.UnramifiedTwistComparison
import Langlands.GroupScheme.IntegralModel.SimplyConnectedCoverModel

/-! # Integral transporters for the tori of an unramified diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme LocalGalois.Separable

universe u

/-- Two maximal tori extending to a reductive model are conjugate by an
unramified integral point of the simply connected derived cover. Every
prescribed geometric conjugation between them can be realized this way. -/
def DiagramIntegralTransportStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {H D C : GroupScheme (Spec (CommRingCat.of F))} (d : D ⟶ H) (π : C ⟶ D),
    IsSimplyConnectedDerivedCover d π →
    ∀ M : IntegralModel ↥𝒪[F] F H, IsReductive M.group →
    ∃ L : IntegralModel ↥𝒪[F] F C, IsReductive L.group ∧ Nonempty (L.Hom M (π ≫ d)) ∧
      L.integralPoints = M.integralPoints.comap (rationalPoints.map (π ≫ d)) ∧
      let A := CommAlgCat.of F (SeparableClosure F)
      let j := C.affinePointsTarget (π ≫ d) A
      unramifiedUnit L = (unramifiedUnit M).comap j ⊓
        (C.affinePointMap (CommAlgCat.ofHom (inertiaFixedField F).val)).range ∧
      ∀ (T S : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ H) (s : S.toGrp ⟶ H),
        IsMaximalTorus t → IsMaximalTorus s →
        ∀ (Q : IntegralModel ↥𝒪[F] F T.toGrp) (P : IntegralModel ↥𝒪[F] F S.toGrp),
        IsReductive Q.group → Nonempty (Q.Hom M t) →
        IsReductive P.group → Nonempty (P.Hom M s) →
        let U := (affinePointsTarget T.toGrp t A).range
        let V := (affinePointsTarget S.toGrp s A).range
        (∃ h ∈ unramifiedUnit L, U.map (MulAut.conj (j h)).toMonoidHom = V) ∧
        ∀ x : H.affinePoints A, U.map (MulAut.conj x).toMonoidHom = V →
          ∃ h ∈ unramifiedUnit L, ∀ a ∈ U, j h * a * (j h)⁻¹ = x * a * x⁻¹


end Langlands.Endoscopy.Weighted
