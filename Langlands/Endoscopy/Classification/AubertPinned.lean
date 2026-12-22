import Langlands.Endoscopy.Classification.AubertCoordinates
import Langlands.GroupScheme.GeneralLinearContragredient
import Langlands.GroupScheme.GeneralLinearSmoothProof
import Langlands.GroupScheme.Rational.UnipotentCompactProP
import Langlands.GroupScheme.InnerAutomorphism
import Langlands.Endoscopy.GLTwist

/-! # The pinned split GL automorphism in rational matching coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification
open SimultaneousTransfer Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Shimura.KottwitzDual
open scoped PointInstances
universe u v w i g r o a b d

namespace PrincipalCuts.SplitGL
variable (n : ℕ) (F : Type b) [Field F]

abbrev scheme := groupScheme (Fin n) (CommRingCat.of F)

instance affine : IsAffine (scheme n F).X.left :=
  isAffine_groupScheme (Fin n) (CommRingCat.of F)

instance affineHom : IsAffineHom (scheme n F).X.hom :=
  isAffineHom_groupScheme (Fin n) (CommRingCat.of F)

instance finiteType : LocallyOfFiniteType (scheme n F).X.hom := by
  let : Smooth (scheme n F).X.hom := smoothStatement (Fin n) (CommRingCat.of F)
  infer_instance

/-- The point giving the alternating signs in the matrix pinning. -/
def anti : rationalPoints (scheme n F) :=
  (rationalPointsEquiv n (CommRingCat.of F)).symm (signedAntidiagonalUnit n F)

/-- Inverse transpose followed by conjugation by the signed antidiagonal. -/
def pinned : scheme n F ≅ scheme n F :=
  contragredientIso (Fin n) (CommRingCat.of F) ≪≫ (scheme n F).innerIso (anti n F)

private theorem conj_apply (a z : rationalPoints (scheme n F)) :
    z ≫ ((scheme n F).innerIso a).hom.hom.hom = a * z * a⁻¹ := by
  have h : (scheme n F).constantPoint a (Over.mk (𝟙 (Spec (CommRingCat.of F)))) = a := by
    change (𝟙 (Over.mk (𝟙 (Spec (CommRingCat.of F))))) ≫ a = a
    exact Category.id_comp _
  rw [comp_innerIso_hom, h]

private theorem compose {G : GroupScheme (Spec (CommRingCat.of F))}
    (e f : G ≅ G) (z : rationalPoints G) :
    rationalPoints.mapEquiv (e ≪≫ f) z = (z ≫ e.hom.hom.hom) ≫ f.hom.hom.hom := by
  rw [rationalPoints.mapEquiv_apply, rationalPoints.map_apply, Iso.trans_hom,
    Grp.comp_hom_hom, Category.assoc]

private theorem contra (R : CommRingCat.{b})
    (z : Over.mk (𝟙 (Spec R)) ⟶ (groupScheme (Fin n) R).X) :
    rationalPointsEquiv n R (z ≫ (contragredientIso (Fin n) R).hom.hom.hom) =
      matrixContragredient (Fin n) R (rationalPointsEquiv n R z) := by
  unfold rationalPointsEquiv
  rw [MulEquiv.trans_apply, pointsEquiv_contragredientIso, MulEquiv.trans_apply,
    glRingEquiv_eq_map, glRingEquiv_eq_map, ← matrixContragredient_map]

set_option maxHeartbeats 750000 in
theorem matrix_pinned (z : rationalPoints (scheme n F)) :
    rationalPointsEquiv n (CommRingCat.of F) (rationalPoints.mapEquiv (pinned n F) z) =
      Shimura.KottwitzDual.twist n F (rationalPointsEquiv n (CommRingCat.of F) z) := by
  rw [pinned, compose, conj_apply, map_mul, map_mul, map_inv, anti,
    MulEquiv.apply_symm_apply, contra, Shimura.KottwitzDual.twist_apply]
  rfl

theorem involutive : Function.Involutive (rationalPoints.mapEquiv (pinned n F)) := by
  intro z
  apply (rationalPointsEquiv n (CommRingCat.of F)).injective
  rw [matrix_pinned, matrix_pinned, Shimura.KottwitzDual.twist_twist]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

def matrix : rationalPoints (scheme n F) ≃ₜ* Langlands.GeneralLinear n F :=
  rationalPointsMatrixHomeomorph (F := F) n

theorem matrix_twist (z : rationalPoints (scheme n F)) :
    matrix n F (rationalPoints.mapEquiv (pinned n F) z) = Shimura.KottwitzDual.twist n F (matrix n F z) :=
  matrix_pinned n F z

end PrincipalCuts.SplitGL

namespace PacketTable.GLComparison
open PrincipalCuts.SplitGL
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H)

/-- The split case of the comparison, with no coefficient automorphism. -/
def Split : Prop := ∀ g, Y.X.θ g = Shimura.KottwitzDual.twist x.G.degree E.Carrier g

theorem Split.involutive {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H} (h : Y.Split) :
    Function.Involutive Y.X.θ := by
  intro g
  rw [h, h, Shimura.KottwitzDual.twist_twist]

/-- Only the volume calibrations remain to identify the two split GL charts. -/
def splitCoordinates (h : Y.Split) :
    letI := H.topology
    letI := H.valuativeRel
    letI := H.localField
    ∀ (P : Source (pinned x.G.degree E.Carrier))
      (Ω : TopologicalSpace.PositiveCompacts (rationalPoints (scheme x.G.degree E.Carrier))),
      P.dg Ω = (D.gl x).glGroup.haar
        ((fun y => Y.target (matrix x.G.degree E.Carrier y)) '' (Ω : Set _)) →
      P.dg Ω = (D.gl z.original).glGroup.haar
        ((fun y => Y.source (matrix x.G.degree E.Carrier y)) '' (Ω : Set _)) →
      Y.Coordinates P := by
  letI := H.topology
  letI := H.valuativeRel
  letI := H.localField
  intro P Ω v w
  exact ⟨matrix x.G.degree E.Carrier, fun y =>
    (matrix_twist x.G.degree E.Carrier y).trans (h _).symm, Ω, v, w⟩

end PacketTable.GLComparison
end Langlands.Endoscopy.Classification
