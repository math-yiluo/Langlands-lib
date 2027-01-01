import Langlands.Endoscopy.Weighted.GeometricDiscProjection

/-! # Sections on one geometric branch in cyclic coordinates -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
open Langlands.GroupScheme Langlands.Ngo Langlands.Ngo.Hitchin Langlands.Ngo.FamilyDisc
open Langlands.Ngo.Hitchin.DiscProduct
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 160000

namespace Langlands.Ngo.Hitchin.DiscProduct
variable {S T : Scheme.{u}} (f : T ⟶ S) {H : GroupScheme S} {J : GroupScheme T}
  (e : (baseChange f).obj H ≅ J) {U W : Over S} {V Z : Over T}
  (i : (Over.map f).obj V ≅ U) (j : (Over.map f).obj Z ≅ W) (v : Z ⟶ V) (w : W ⟶ U)
  (h : (Over.map f).map v ≫ i.hom = j.hom ≫ w)

include h in
theorem liftSections_square (a : U ⟶ H.X) :
    liftSections f e j (w ≫ a) = v ≫ liftSections f e i a := by
  apply (isoPointsEquiv e Z).symm.injective
  apply (baseChangePointsEquiv f H Z).injective
  have he : (isoPointsEquiv e Z).symm (v ≫ liftSections f e i a) =
      v ≫ (isoPointsEquiv e V).symm (liftSections f e i a) := by
    apply (isoPointsEquiv e Z).injective
    rw [MulEquiv.apply_symm_apply, isoPointsEquiv_apply, Category.assoc,
      ← isoPointsEquiv_apply, MulEquiv.apply_symm_apply]
  rw [he, baseChangePointsEquiv_naturality, liftSections_down, liftSections_down,
    ← Category.assoc, ← h, Category.assoc]

include h in
theorem liftSections_extends (a : W ⟶ H.X) :
    (∃ d : U ⟶ H.X, w ≫ d = a) ↔ (∃ d : V ⟶ J.X, v ≫ d = liftSections f e j a) := by
  constructor
  · rintro ⟨d,rfl⟩
    exact ⟨_,(liftSections_square f e i j v w h d).symm⟩
  · rintro ⟨d,hd⟩
    obtain ⟨b,rfl⟩ := (liftSections f e i).surjective d
    exact ⟨b,(liftSections f e j).injective ((liftSections_square f e i j v w h b).trans hd)⟩
end Langlands.Ngo.Hitchin.DiscProduct

namespace Langlands.Endoscopy.Weighted.CurveFrame.BranchChoice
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
local notation "t₀" => fieldMap (k := k) Ω₀
local notation "γ₀" => geometricCoordinates X δ
local notation "H₀" => familyGroup X H (GeometricPicard.test k)
local notation "G₀" => discGroup X δ x H
private local instance integralCurve : IsIntegral (geometricCurve X).left :=
  inferInstanceAs (IsIntegral (geom X))
private local instance noetherianCurve : NoetherianSpace (geometricCurve X).left :=
  inferInstanceAs (NoetherianSpace (geom X))
private local instance smoothCurve : SmoothOfRelativeDimension 1 (geometricCurve X).hom :=
  inferInstanceAs (SmoothOfRelativeDimension 1 (Limits.pullback.fst t₀ X.hom))
private local instance separatedCurve : IsSeparated (geometricCurve X).hom :=
  inferInstanceAs (IsSeparated (Limits.pullback.fst t₀ X.hom))
local notation "F₀" => closedDiagram Y₀ γ₀
local notation "u₀" => B.punctureComparison δ i γ₀ (B.coordinates_point δ i)

/-- A cyclic factor of the loop group as sections on the corresponding geometric puncture. -/
def branchSections : (Loop.loop G₀).obj B.coeff ≃* ((F₀).puncture (B.point i) ⟶ J.X) :=
  (projectedLoops X δ x (B.project i) H).symm.trans (liftSections f₀ e u₀)

theorem branchSections_integral (a : (Loop.loop G₀).obj B.coeff) :
    a ∈ Loop.integral G₀ B.coeff ↔
      ∃ d : (F₀).disc (B.point i) ⟶ J.X, (F₀).incl (B.point i) ≫ d = B.branchSections δ i H e a := by
  obtain ⟨b,rfl⟩ := (projectedLoops X δ x (B.project i) H).surjective a
  rw [projectedLoops_integral, branchSections, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  exact liftSections_extends f₀ e _ _ _ _ (B.comparison_comm δ i γ₀ (B.coordinates_point δ i)) b

theorem branchSections_rational [IsAffineHom H.X.hom] (p : generic X ⟶ (H₀).X) :
    B.branchSections δ i H e (B.chart δ H (branch X δ x ≫ p) i) =
      (F₀).field (B.point i) ≫ liftRational Y₀ e p := by
  rw [chart_apply, ← projectedLoops_project, branchSections, MulEquiv.trans_apply,
    MulEquiv.symm_apply_apply, ← Category.assoc]
  exact liftRational_restrict Y₀ e γ₀ (B.point i) u₀ (projectedBranch X δ x (B.project i)) p

end Langlands.Endoscopy.Weighted.CurveFrame.BranchChoice
