import Langlands.Endoscopy.Weighted.DiscModelComparison
import Langlands.Endoscopy.Weighted.GeometricBranchSections

/-! # Loop coordinates on the geometric disc of a cyclic branch -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Langlands.GroupScheme Langlands.Ngo Langlands.Ngo.Hitchin Langlands.Ngo.FamilyDisc
open Langlands.Ngo.Hitchin.DiscProduct Langlands.Ngo.Hitchin.DiscLoop
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 180000

namespace Langlands.Endoscopy.Weighted.CurveFrame
open private projectedPunctureIso from Langlands.Endoscopy.Weighted.ProjectedDisc

private theorem projectedLoops_fst {k : Type u} [Field k] (X : Over (Spec (.of k)))
    (δ : ∀ x : Places X, Coordinate X x.val) (x : Places X)
    {B : CommAlgCat.{u} (X.left.residueField x.val)} (p : atPoint X x.val (coeffs k) ⟶ B)
    (H : GroupScheme X.left)
    (a : projectedPuncture X δ x p ⟶ (familyGroup X H (GeometricPicard.test k)).X) :
    (projectedLoops X δ x p H a).left ≫ pullback.fst H.X.hom (coordMap X δ x) =
      a.left ≫ pullback.fst H.X.hom (family X (GeometricPicard.test k)).hom := by
  have h := congrArg Over.Hom.left (compareSections_down (family X (GeometricPicard.test k)).hom
    (coordMap X δ x) H (projectedPunctureIso X δ x p) a)
  exact h.trans (Category.id_comp _)

namespace BranchChoice
variable {k : Type u} [Field k] [Finite k] {X : Over (Spec (.of k))}
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  [IsIntegral (geom X)] [NoetherianSpace (geom X)]
  (δ : ∀ x : Places X, Coordinate X x.val) {x : Places X} {n : ℕ} (B : BranchChoice X x n)
  (i : Fin (n+1)) (H : GroupScheme X.left)
  {J : GroupScheme (curve (geometricCurve X) (CommAlgCat.of (AlgebraicClosure k) (AlgebraicClosure k)))}
  (e : (baseChange (family (geometricCurve X)
    (test (CommAlgCat.of (AlgebraicClosure k) (AlgebraicClosure k)))).hom).obj
      (familyGroup X H (GeometricPicard.test k)) ≅ J)

local notation "Ω₀" => AlgebraicClosure k
local notation "A₀" => CommAlgCat.of Ω₀ Ω₀
local notation "Y₀" => geometricCurve X
local notation "f₀" => Over.hom (family Y₀ (test A₀))
local notation "b₀" => Over.hom (family X (GeometricPicard.test k))
local notation "c₀" => coordMap X δ x
local notation "γ₀" => geometricCoordinates X δ
local notation "H₀" => familyGroup X H (GeometricPicard.test k)
local notation "G₀" => discGroup X δ x H
local notation "y₀" => Subtype.val (B.point i)
local notation "d₀" => FamilyDisc.discMap Y₀ y₀ A₀ (γ₀ y₀)
local notation "K₀" => CommRingCat.of (atPoint Y₀ y₀ A₀)
local notation "L₀" => selfTest K₀
local notation "u₀" => B.punctureComparison δ i γ₀ (B.coordinates_point δ i)
local notation "J₀" => Functor.obj (baseChange d₀) J

/-- The map to the original coordinate disc, with the cyclic coefficient correction. -/
abbrev discProjection := (B.discChange δ i).hom ≫ (Loop.discSpec B.coeff).hom
local notation "r₀" => B.discProjection δ i

theorem discProjection_over : r₀ ≫ c₀ = (d₀ ≫ f₀) ≫ b₀ := by
  have hd := Over.w (B.discComparison δ i γ₀ (B.coordinates_point δ i)).hom
  change (B.discChange δ i).hom ≫ (Loop.discSpecMap (B.project i)).left ≫
    (disc X δ x).hom = d₀ ≫ f₀ at hd
  have hp := Over.w (discIso X δ x).hom
  change 𝟙 _ ≫ (disc X δ x).hom ≫ b₀ = (Loop.discSpec (atPoint X x.val (coeffs k))).hom ≫ c₀ at hp
  rw [Category.id_comp] at hp
  rw [← hd, discProjection, Category.assoc, Category.assoc, Category.assoc, hp, ← Category.assoc
    (Loop.discSpecMap (B.project i)).left, Over.w]

/-- The puncture comparison as a morphism over the original coordinate disc. -/
def overPuncture : (Over.map r₀).obj (Loop.puncturedSpec L₀) ⟶ Loop.puncturedSpec B.coeff :=
  Over.homMk (B.punctureChange δ i).hom (by
    change _ = (Loop.puncturedSpec L₀).hom ≫ r₀
    rw [← Over.w (Loop.puncture L₀), Category.assoc, selfTest_comp,
      ← Over.w (Loop.puncture B.coeff), ← Category.assoc, discProjection, ← Category.assoc]
    exact congrArg (· ≫ (Loop.discSpec B.coeff).hom) (B.punctureChange_comm δ i).symm)

/-- The disc group over a geometric point in terms of the residue field model. -/
abbrev branchModel : (baseChange r₀).obj G₀ ≅ J₀ :=
  discModel b₀ f₀ c₀ d₀ r₀ (B.discProjection_over δ i) e

/-- Convert a cyclic loop factor to loops on the geometric coordinate disc. -/
def branchLoops : (Loop.loop G₀).obj B.coeff ≃* (Loop.loop J₀).obj L₀ :=
  (B.branchSections δ i H e).trans (punctureLoop (k := K₀) J d₀)

theorem branchLoops_integral (a : (Loop.loop G₀).obj B.coeff) :
    a ∈ Loop.integral G₀ B.coeff ↔ B.branchLoops δ i H e a ∈ Loop.integral J₀ L₀ := by
  exact (B.branchSections_integral δ i H e a).trans
    (punctureLoop_integral (k := K₀) J d₀ (B.branchSections δ i H e a)).symm

local notation "R₀" => readDisc b₀ f₀ c₀ d₀ r₀ (B.discProjection_over δ i)

theorem readDisc_branchLoops (a : (Loop.loop G₀).obj B.coeff) :
    R₀ e (Loop.puncturedSpec L₀) (B.branchLoops δ i H e a) = B.overPuncture δ i ≫ a := by
  obtain ⟨z,rfl⟩ := (projectedLoops X δ x (B.project i) H).surjective a
  apply (baseChangePointsEquiv c₀ H _).injective
  apply Over.OverMorphism.ext
  rw [baseChangePointsEquiv_left, baseChangePointsEquiv_left, readDisc_fst, Over.comp_left,
    Category.assoc (B.overPuncture δ i).left, projectedLoops_fst, branchLoops,
    MulEquiv.trans_apply, branchSections, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  erw [← Category.assoc, punctureLoop_fst (k := K₀) J d₀ (liftSections f₀ e u₀ z)]
  have hl := congrArg Over.Hom.left (liftSections_down f₀ e u₀ z)
  change ((liftSections f₀ e u₀ z).left ≫ e.inv.hom.hom.left) ≫
    pullback.fst (H₀).X.hom f₀ = (B.overPuncture δ i).left ≫ z.left at hl
  simp only [← Category.assoc]
  exact congrArg (· ≫ pullback.fst H.X.hom b₀) hl

variable (H' : GroupScheme X.left)
  {J' : GroupScheme (curve (geometricCurve X) (CommAlgCat.of (AlgebraicClosure k) (AlgebraicClosure k)))}
  (e' : (baseChange (family (geometricCurve X)
    (test (CommAlgCat.of (AlgebraicClosure k) (AlgebraicClosure k)))).hom).obj
      (familyGroup X H' (GeometricPicard.test k)) ≅ J')

theorem branchLoops_map (j : G₀ ⟶ discGroup X δ x H') (v : J₀ ⟶ (baseChange d₀).obj J')
    (hc : (baseChange r₀).map j ≫ (B.branchModel δ i H' e').hom =
      (B.branchModel δ i H e).hom ≫ v) (a : (Loop.loop G₀).obj B.coeff) :
    B.branchLoops δ i H' e' (a ≫ j.hom.hom) = B.branchLoops δ i H e a ≫ v.hom.hom := by
  apply (R₀ e' (Loop.puncturedSpec L₀)).injective
  rw [readDisc_map _ _ _ _ _ _ e e' j v hc, readDisc_branchLoops, readDisc_branchLoops,
    Category.assoc]

end BranchChoice
end Langlands.Endoscopy.Weighted.CurveFrame
