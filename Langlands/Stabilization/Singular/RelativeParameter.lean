import Langlands.Stabilization.Singular.RelativeRegular
import Langlands.Stabilization.Singular.CentralizerPairs
import Langlands.Stabilization.Singular.ParameterDescent
import Langlands.Stabilization.Singular.RootPairMatch

/-! # Relative regularity and restriction of fixed dual points -/

noncomputable section
open CategoryTheory AlgebraicGeometry Multiplicative
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Singular
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Endoscopy.LocalDuality
open TwistedElliptic TwistedElliptic.GeometricRoot
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Test relative regularity after extension of the two embeddings and
of the point to the algebraic closure. -/
def IsGeometricallyRelativelyRegular {F : Type} [Field F]
    {G H : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    (hH : IsConnectedReductive H) {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G) (j : T.toGrp ⟶ H) (t : rationalPoints T.toGrp) : Prop :=
  let b := toAlgebraicClosure F
  let B := GroupScheme.baseChange b
  let y := (baseChangeBasePointsEquiv b T.toGrp).symm (toUnit (Over.mk b) ≫ t)
  letI := hG.isAffineHom
  letI := hH.isAffineHom
  letI : IsAffineHom (overClosure G).X.hom := by
    change IsAffineHom (Limits.pullback.snd G.X.hom b)
    infer_instance
  letI : IsAffineHom (overClosure H).X.hom := by
    change IsAffineHom (Limits.pullback.snd H.X.hom b)
    infer_instance
  IsRelativelyRegular (T := geometric T) (B.map i) (B.map j) y

/-- The endoscopic point comes from the fixed dual centre of the second
 group. It comes from that of the full centralizer precisely at relatively
 regular points, equivalently when the two subsystems at the point agree. -/
def RelativeParameterStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F]
    (G I H : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (hI : IsConnectedReductive I) (hH : IsConnectedReductive H)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
    (t : rationalPoints T.toGrp) (c : I ⟶ G) (a : T.toGrp ⟶ I) (hi : IsMaximalTorus i),
    (G.pointCentralizer (rationalPoints.map i t)).IsRepresentedBy c →
    IsClosedSubgroup c → a ≫ c = i →
    ∀ (s : fixedDual (torusAction F (AlgebraicClosure F) T)) (j : T.toGrp ⟶ H),
      IsEndoscopicEmbedding hG hH i s j →
      let L := AlgebraicClosure F
      (∃! z : fixedDual (fundamentalGroupGalois F H L hH),
        fixedCentreRestriction F L T hi.1 H hH j z = s) ∧
      (IsGeometricallyRelativelyRegular hG hH i j t ↔
        pairs hI a = {p ∈ pairs hH j | IsTrivialAtPoint t p.1}) ∧
      (IsGeometricallyRelativelyRegular hG hH i j t ↔
        ∃! κ : fixedDual (fundamentalGroupGalois F I L hI),
          fixedCentreRestriction F L T hi.1 I hI a κ = s)

end Langlands.Stabilization.Singular
