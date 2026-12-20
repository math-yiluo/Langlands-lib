import Langlands.Endoscopy.Weighted.GeometricFixedCoset
import Langlands.Endoscopy.Weighted.LeviUnitClasses
import Langlands.Endoscopy.Weighted.SurvivingTwists
import Langlands.Endoscopy.Weighted.TwistCentralLifts

/-! # The integral twist model at a hyperspecial twisted point -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField

universe u v w

/-- At an integral twisted point with tame automorphism, the model
over the maximal unramified extension supplies the Frobenius, integral
component data and support factorization for the twist count. -/
def HyperspecialTwistModelStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (M : IntegralModel ↥𝒪[F] F G), IsReductive M.group →
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    WaldspurgerGroupBound F G →
    ∀ (α : Aut G) (m : ℕ), 0 < m → (residueChar F).Coprime m → α ^ m = 1 →
    (∃ f : M.Hom M α.asIso.hom, IsIso f.hom) →
    ∀ (D : GroupScheme (Spec (CommRingCat.of F))) (i : D ⟶ G), IsConnectedFixed α i →
    let Γ := SeparableClosure F ≃ₐ[F] SeparableClosure F
    let A := CommAlgCat.of F (SeparableClosure F)
    let N := (D.affinePointsTarget i A).range
    let τ := G.affinePointsTarget α.asIso.hom A
    let I := twistIsotropy τ N
    let K := unramifiedUnit M
    ∀ {X : Type v} (B : TwistedSpace (G.affinePoints A) X) (ξ : X),
    (B.ad ξ).toMonoidHom = τ →
    ∀ {C : Type w} [CommGroup C] (q : I →* C),
    Function.Surjective q → q.ker.map I.subtype = N →
    ∃ T : IntegralTwistModel Γ B ⊤ I N K ξ (twistedCoset B K ξ) C, T.q = q

end Langlands.Endoscopy.Weighted
