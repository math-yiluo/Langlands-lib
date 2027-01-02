import Langlands.Endoscopy.Weighted.GeometricBranchLoops
import Langlands.Endoscopy.Weighted.LaurentExpansionSquare
import Langlands.Ngo.Hitchin.GeometricPuncture

/-! # The disc square and group projection on a geometric branch -/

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
open CompletedLoops

variable {k : Type u} [Field k] [Finite k] {X : Over (Spec (.of k))}
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]

local notation "Ω₀" => AlgebraicClosure k
local notation "A₀" => CommAlgCat.of Ω₀ Ω₀
local notation "Y₀" => geometricCurve X
local notation "t₀" => fieldMap (k := k) Ω₀
private local instance smoothCurve : SmoothOfRelativeDimension 1 (geometricCurve X).hom :=
  inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst t₀ X.hom))
private local instance separatedCurve : IsSeparated (geometricCurve X).hom :=
  inferInstanceAs (IsSeparated (pullback.fst t₀ X.hom))

/-- The coefficient field of the disc at a closed geometric point. -/
@[instance_reducible] def geometricField (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
    (y : BranchSplitting.Closed (geom X)) : Field (atPoint (geometricCurve X) y.val A₀) :=
  (MulEquiv.isField (Field.toIsField Ω₀) (atPointEquiv (geometricCurve X) Ω₀ y.val
    y.property).toMulEquiv).toField

namespace BranchChoice
variable (δ : ∀ x : Places X, Coordinate X x.val) {x : Places X} {n : ℕ}
  (B : BranchChoice X x n) (i : Fin (n+1))
local notation "y₀" => Subtype.val (B.point i)
local notation "K₀" => atPoint Y₀ y₀ A₀
attribute [local instance] geometricField

/-- The cyclic coefficient correction identifies the disc and its puncture. -/
def branchSquare : DiscSquare (PowerSeries K₀) (LaurentSeries K₀)
    (PowerSeries Ω₀) (LaurentSeries Ω₀) where
  disc := B.discChange δ i
  puncture := B.punctureChange δ i
  comm := B.punctureChange_comm δ i

variable [IsIntegral (geom X)] [NoetherianSpace (geom X)] (H : GroupScheme X.left)
  {J : GroupScheme (curve (geometricCurve X) (CommAlgCat.of (AlgebraicClosure k) (AlgebraicClosure k)))}
  (e : (baseChange (family (geometricCurve X)
    (test (CommAlgCat.of (AlgebraicClosure k) (AlgebraicClosure k)))).hom).obj
      (familyGroup X H (GeometricPicard.test k)) ≅ J)
local notation "G₀" => discGroup X δ x H
local notation "d₀" => FamilyDisc.discMap Y₀ y₀ A₀ (geometricCoordinates X δ y₀)
local notation "J₀" => Functor.obj (baseChange d₀) J
local notation "r₀" => B.discProjection δ i

/-- Project from the geometric disc group to the group on the original disc. -/
def groupProjection : (Over.map r₀).obj (J₀).X ⟶ (G₀).X :=
  baseChangePointsEquiv r₀ G₀ (J₀).X (B.branchModel δ i H e).inv.hom.hom

theorem branchLoops_projection (a : (Loop.loop G₀).obj B.coeff) :
    (B.branchLoops δ i H e a).left ≫ (B.groupProjection δ i H e).left =
      (B.branchSquare δ i).puncture.hom ≫ a.left := by
  have h := congrArg Over.Hom.left (B.readDisc_branchLoops δ i H e a)
  change ((B.branchLoops δ i H e a).left ≫ (B.branchModel δ i H e).inv.hom.hom.left) ≫
    pullback.fst (G₀).X.hom r₀ = _ at h
  rw [Category.assoc] at h
  exact h

end BranchChoice
end Langlands.Endoscopy.Weighted.CurveFrame
