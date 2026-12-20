import Langlands.Endoscopy.Weighted.UnramifiedTwistAlignment
import Langlands.GroupScheme.IntegralModel.Iso

/-! # Comparison of the integral models of two twisted centralizers -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField

universe u v

/-- An integral model of a subgroup realizing intersection with the ambient
hyperspecial both on rational and on unramified points. -/
def IsIntersectedModel {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {D G : GroupScheme (Spec (CommRingCat.of F))} (i : D ⟶ G)
    (N : IntegralModel ↥𝒪[F] F D) (M : IntegralModel ↥𝒪[F] F G) : Prop :=
  IsReductive N.group ∧ (∃ e : N.Hom M i, IsClosedSubgroup e.hom) ∧
    N.integralPoints = M.integralPoints.comap (rationalPoints.map i) ∧
    unramifiedUnit N = (unramifiedUnit M).comap
      (D.affinePointsTarget i (CommAlgCat.of F (SeparableClosure F)))

/-- Correct the transporter by a neutral point so its conjugation descends
and carries the first intersected model isomorphically to the second. -/
def UnramifiedTwistComparisonStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (M : IntegralModel ↥𝒪[F] F G), IsReductive M.group →
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    WaldspurgerGroupBound F G →
    let Γ := SeparableClosure F ≃ₐ[F] SeparableClosure F
    let A := CommAlgCat.of F (SeparableClosure F)
    ∀ {X : Type v} {B : TwistedSpace (G.affinePoints A) X} (T : HyperspecialTwistData M B),
    T.base ∈ T.unit →
    ∀ y ∈ twistLocus Γ ⊤ T.I, B.conj y⁻¹ T.base ∈ T.unit →
      ∀ (δ : Aut G), (B.ad (B.conj y⁻¹ T.base)).toMonoidHom = G.affinePointsTarget δ.asIso.hom A →
      ∀ (H : GroupScheme (Spec (CommRingCat.of F))) (j : H ⟶ G), IsConnectedFixed δ j →
      ∃ d ∈ T.N, let k := y * d
        k ∈ unramifiedUnit M ∧ B.conj k⁻¹ T.base = B.conj y⁻¹ T.base ∧
        (∀ σ : Γ, (σ • k)⁻¹ * k ∈ twistCenter (B.ad T.base).toMonoidHom) ∧
        ∃ (c : G ≅ G) (q : T.D ≅ H),
          G.affinePointsTarget c.hom A = (MulAut.conj k).toMonoidHom ∧
          Nonempty (M.Iso M c) ∧ q.hom ≫ j = T.i ≫ c.hom ∧
          ∃ (N : IntegralModel ↥𝒪[F] F T.D) (P : IntegralModel ↥𝒪[F] F H),
            IsIntersectedModel T.i N M ∧ IsIntersectedModel j P M ∧
            Nonempty (N.Iso P q) ∧
            N.integralPoints.map (rationalPoints.map q.hom) = P.integralPoints ∧
            (unramifiedUnit N).map (T.D.affinePointsTarget q.hom A) = unramifiedUnit P

end Langlands.Endoscopy.Weighted
