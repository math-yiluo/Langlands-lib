import Langlands.Endoscopy.Weighted.IntegralFixed
import Langlands.Endoscopy.Weighted.LeviUnitClasses
import Langlands.Endoscopy.Weighted.SurvivingTwists
import Langlands.Endoscopy.Weighted.TwistCentralLifts
import Langlands.GroupScheme.GaloisPointRational

/-! # Rational twisted points and transport of the connected centralizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison CharZeroLocalField

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {X : Type v}

/-- Embedding of rational points into geometric points over the separable closure. -/
def twistRationalMap (F : Type u) [Field F] (G : GroupScheme (Spec (CommRingCat.of F))) :=
  (GaloisPoint.extend F (SeparableClosure F) G).comp (rationalCoeffEquiv F G).toMonoidHom

/-- A twisted hyperspecial origin and a rational tame point `η`. Only the
origin is required to preserve the reductive model. -/
structure HyperspecialTwistData (M : IntegralModel ↥𝒪[F] F G)
    (B : TwistedSpace (G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X) where
  origin : X
  base : X
  rational : base ∈ twistedCoset B (twistRationalMap F G).range origin
  β : Aut G
  originAction : (B.ad origin).toMonoidHom =
    G.affinePointsTarget β.asIso.hom (CommAlgCat.of F (SeparableClosure F))
  extendsOrigin : ∃ f : M.Hom M β.asIso.hom, IsIso f.hom
  α : Aut G
  action : (B.ad base).toMonoidHom =
    G.affinePointsTarget α.asIso.hom (CommAlgCat.of F (SeparableClosure F))
  m : ℕ
  pos : 0 < m
  tame : (residueChar F).Coprime m
  power : α ^ m = 1
  D : GroupScheme (Spec (CommRingCat.of F))
  i : D ⟶ G
  neutral : IsConnectedFixed α i

namespace HyperspecialTwistData

variable {M : IntegralModel ↥𝒪[F] F G}
  {B : TwistedSpace (G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  (T : HyperspecialTwistData M B)

/-- Image of the geometric points of the connected twisted centralizer. -/
def N := (T.D.affinePointsTarget T.i (CommAlgCat.of F (SeparableClosure F))).range

/-- The geometric subgroup `Z_G^θ G_η`. -/
def I := twistIsotropy (B.ad T.base).toMonoidHom T.N

/-- The twisted unit on rational points, inside the geometric space. -/
def unit := twistedCoset B (M.integralPoints.map (twistRationalMap F G)) T.origin

end HyperspecialTwistData

/-- The point `y η y⁻¹` is rational for `y ∈ Y_η`. Its action preserves
the model whenever the point belongs to the twisted unit. Its connected
centralizer and the subgroup `I` are obtained by geometric conjugation. -/
def TransportedTwistStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (M : IntegralModel ↥𝒪[F] F G), IsReductive M.group →
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    WaldspurgerGroupBound F G →
    let Γ := SeparableClosure F ≃ₐ[F] SeparableClosure F
    let A := CommAlgCat.of F (SeparableClosure F)
    ∀ {X : Type v} {B : TwistedSpace (G.affinePoints A) X} (T : HyperspecialTwistData M B),
    ∀ y ∈ twistLocus Γ ⊤ T.I,
    let ξ := B.conj y⁻¹ T.base
    ξ ∈ twistedCoset B (twistRationalMap F G).range T.origin ∧
      ∃ δ : Aut G, δ ^ T.m = 1 ∧ (B.ad ξ).toMonoidHom = G.affinePointsTarget δ.asIso.hom A ∧
        (ξ ∈ T.unit → ∃ f : M.Hom M δ.asIso.hom, IsIso f.hom) ∧
        (∃ (H : GroupScheme (Spec (CommRingCat.of F))) (j : H ⟶ G), IsConnectedFixed δ j) ∧
        ∀ (H : GroupScheme (Spec (CommRingCat.of F))) (j : H ⟶ G), IsConnectedFixed δ j →
          let N' := (H.affinePointsTarget j A).range
          IsClosedSubgroup j ∧ IsConnectedReductive H ∧
          N' = T.N.map (MulAut.conj y).toMonoidHom ∧
          twistIsotropy (B.ad ξ).toMonoidHom N' = T.I.map (MulAut.conj y).toMonoidHom

end Langlands.Endoscopy.Weighted
