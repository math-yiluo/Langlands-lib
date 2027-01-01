import Langlands.Endoscopy.TwistedTransferFactor.ChartDiscriminant
import Langlands.Endoscopy.TwistedTransferFactor.Discriminant

/-! # The fourth factor with the ambient torus removed -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor
open Langlands.GroupScheme SimultaneousTransfer
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {F : Type u} [Field F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [LocallyOfFiniteType G.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} (N : NormData α θ)

/-- The rational source determinant in the sign convention `1 - a`,
with the moving directions of the pinned torus removed. -/
def ksDet (p : rationalPoints G) : F := movingDet (adjointDifferential α p) / N.det

/-- Fourth factor using the ambient torus quotient of KS §4.5 on the source
and the projected discriminant on the target. -/
def ksFourth [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [LocallyOfFiniteType H.X.hom] (E : Auxiliary θ φ) (δ : Regular φ) (p : Regular α) : ℂ :=
  (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (ksDet N p.val)) : ℂ) /
    sqrtDiscriminant θ (E.project δ.val)

local instance geometricFinite :
    LocallyOfFiniteType ((GroupScheme.baseChange (toAlgebraicClosure F)).obj G).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (toAlgebraicClosure F))
  infer_instance

/-- Geometric realization of the rational determinant, the local conversion
factor, and invariance for changes of representatives. -/
def FourthStatement : Prop :=
  (∀ {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [LocallyOfFiniteType G.X.hom]
    {α : G ≅ G} {θ : H ≅ H} (N : NormData α θ) (p : Regular α)
    (t : rationalPoints N.chart.P.torus.toGrp) (x : rationalPoints
      ((GroupScheme.baseChange (toAlgebraicClosure F)).obj G)),
    (rationalTwist ((GroupScheme.baseChange (toAlgebraicClosure F)).mapIso α)).conj x
      (N.chart.sourceT t * N.chart.e) = baseChangeBasePoint (toAlgebraicClosure F) G p.val →
      Nonempty (RegularModel ((GroupScheme.baseChange (toAlgebraicClosure F)).mapIso α)
        (N.chart.sourceT t * N.chart.e)) ∧
      algebraMap F (AlgebraicClosure F) (ksDet N p.val) = signedChartDet N.chart t) ∧
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} (N : NormData α θ) (E : Auxiliary θ φ),
    N.twistRoot ≠ 0 ∧
    (∀ δ p, Transfer.deltaIV α E δ p = N.twistRoot * ksFourth N E δ p) ∧
    ∀ (δ ε : Regular φ) (c : rationalPoints E.C.toGrp) (p q : Regular α),
      geometricConjugate φ (E.includeCenter c * δ.val) ε.val → geometricConjugate α p.val q.val →
        ksFourth N E δ p = ksFourth N E ε q

end Langlands.Endoscopy.TwistedTransferFactor
