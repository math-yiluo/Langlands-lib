import Langlands.Geometry.Building.TameDescent.WeilRestrictionPoints
import Langlands.AlgebraicGeometry.PointTopology.WeilRestrictionRepresentabilityProof

/-! # The Weil evaluation adjunction on scheme-valued points -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k l : Type u) [Field k] [Field l] [Algebra k l] [FiniteDimensional k l]
  (G : GroupScheme (Spec (CommRingCat.of l))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]

local notation "b" => baseMap k l
local notation "H" => weilRestriction k l G
local notation "F" => Over.pullback b
local notation "ev" => weilEvaluation k l G
local notation "Rk" => CommRingCat.of k
local notation "Rl" => CommRingCat.of l

local instance : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom

set_option maxHeartbeats 600000 in
private theorem weilEvaluation_ringTest (C : Type u) [CommRing C] [Algebra k C]
    (p : ringTest k C ⟶ (H).X) :
    (F).map p ≫ (ev).hom.hom =
      (ringBaseChangeSpectrumIso k l C).hom ≫ AffineWeil.pointsEquiv k l G C p := by
  let R := l ⊗[k] C
  let a : C →ₐ[k] R := Algebra.TensorProduct.includeRight
  let e := ringBaseChangeSpectrumIso k l C
  let q := (H).affinePointMap (CommAlgCat.ofHom a) p
  have hq : e.inv ≫ (F).map p = affinePointsBaseChangeMulEquiv k l R H q := by
    apply (affinePointsBaseChangeMulEquiv k l R H).symm.injective
    rw [MulEquiv.symm_apply_apply]
    apply Over.OverMorphism.ext
    rw [affinePointsBaseChangeMulEquiv_symm_left]
    change (e.inv.left ≫ pullback.lift
      (pullback.fst (Spec.algebraMap k C) (Spec.algebraMap k l) ≫ p.left)
      (pullback.snd _ _) _) ≫ pullback.fst (H).X.hom (Spec.algebraMap k l) =
        Spec.map (CommRingCat.ofHom a.toRingHom) ≫ p.left
    rw [Category.assoc, pullback.lift_fst]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ p.left) (ringBaseChangeSpectrumIso_inv_fst k l C))
  have ha : (AlgHom.liftEquiv k l C R) a = AlgHom.id l R := by
    apply Algebra.TensorProduct.ext
    · ext
    · ext c
      change (AlgHom.liftEquiv k l C R a) (1 ⊗ₜ[k] c) = 1 ⊗ₜ[k] c
      simp [a, Algebra.smul_def]
      rfl
  apply (cancel_epi e.inv).mp
  calc
    e.inv ≫ (F).map p ≫ (ev).hom.hom =
        (affinePointsBaseChangeMulEquiv k l R H q) ≫ (ev).hom.hom :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (ev).hom.hom) hq)
    _ = AffineWeil.pointsEquiv k l G C p := by
      rw [weilEvaluation_affinePointMap_of_tower k l G R C a p, ha]
      change G.affinePointMap (𝟙 _) _ = _
      rw [GroupScheme.affinePointMap_id]
      rfl
    _ = e.inv ≫ e.hom ≫ AffineWeil.pointsEquiv k l G C p :=
      (e.inv_hom_id_assoc _).symm

set_option maxHeartbeats 600000 in
/-- The group-scheme evaluation is the scheme-theoretic counit of Weil restriction. -/
theorem weilEvaluation_hom_eq_counit :
    (ev).hom.hom = affineWeilRestrictionCounit k l G.X := by
  let C := (AffineWeil.coordinateAlgebra k l G : Type u)
  let p : ringTest k C ⟶ (H).X := 𝟙 _
  have hev := weilEvaluation_ringTest k l G C p
  have hc := affineWeilRestrictionComparison_affine k l G.X C p
  have he :
      AffineWeil.pointsEquiv k l G C p = affineWeilRestrictionPointEquiv k l G.X C p :=
    congrFun (congrArg (fun e => e.toFun) (AffineWeil.pointsEquiv_eq k l G C)) p
  have h : (F).map p ≫ (ev).hom.hom =
      (F).map p ≫ affineWeilRestrictionCounit k l G.X := by
    exact hev.trans ((congrArg ((ringBaseChangeSpectrumIso k l C).hom ≫ ·) he).trans hc.symm)
  have hmap := (F).map_id (H).X
  calc
    (ev).hom.hom = 𝟙 ((F).obj (H).X) ≫ (ev).hom.hom := (Category.id_comp _).symm
    _ = (F).map p ≫ (ev).hom.hom :=
      congrArg (fun x : (F).obj (H).X ⟶ (F).obj (H).X => x ≫ (ev).hom.hom) hmap.symm
    _ = (F).map p ≫ affineWeilRestrictionCounit k l G.X := h
    _ = 𝟙 ((F).obj (H).X) ≫ affineWeilRestrictionCounit k l G.X :=
      congrArg (fun x : (F).obj (H).X ⟶ (F).obj (H).X =>
        x ≫ affineWeilRestrictionCounit k l G.X) hmap
    _ = affineWeilRestrictionCounit k l G.X := Category.id_comp _

private def baseChangeTestPointHom {B B' : Scheme.{u}} (f : B' ⟶ B) (D : GroupScheme B)
    (T : Over B) :
    (T ⟶ D.X) →* ((Over.pullback f).obj T ⟶ ((GroupScheme.baseChange f).obj D).X) :=
  (GroupScheme.baseChangePointsEquiv f D _).symm.toMonoidHom.comp
    (D.points.map ((Over.mapPullbackAdj f).counit.app T).op).hom

private theorem baseChangeTestPointHom_apply {B B' : Scheme.{u}} (f : B' ⟶ B)
    (D : GroupScheme B) (T : Over B) (z : T ⟶ D.X) :
    baseChangeTestPointHom f D T z = (Over.pullback f).map z := by
  apply (GroupScheme.baseChangePointsEquiv f D _).injective
  change (GroupScheme.baseChangePointsEquiv f D _)
      ((GroupScheme.baseChangePointsEquiv f D _).symm
        ((Over.mapPullbackAdj f).counit.app T ≫ z)) = _
  rw [MulEquiv.apply_symm_apply]
  apply Over.OverMorphism.ext
  rw [GroupScheme.baseChangePointsEquiv_left]
  change pullback.fst T.hom f ≫ z.left =
    pullback.lift (pullback.fst T.hom f ≫ z.left) (pullback.snd T.hom f) _ ≫
      pullback.fst D.X.hom f
  rw [pullback.lift_fst]

/-- Every test scheme over `k` has the same points in the Weil restriction as
its base change has in the original group, via the actual evaluation. -/
def weilTestPointsEquiv (T : Over (Spec Rk)) : (T ⟶ (H).X) ≃* ((F).obj T ⟶ G.X) where
  toEquiv := Equiv.ofBijective (fun p => (F).map p ≫ (ev).hom.hom) (by
    simp only [weilEvaluation_hom_eq_counit]
    exact weilRestrictionRepresentabilityProperties k l G.X T)
  map_mul' x y := by
    change (F).map (x * y) ≫ (ev).hom.hom = ((F).map x ≫ (ev).hom.hom) * ((F).map y ≫ (ev).hom.hom)
    simp only [← baseChangeTestPointHom_apply b H T, map_mul, MonObj.mul_comp]

theorem weilTestPointsEquiv_apply (T : Over (Spec Rk)) (x : T ⟶ (H).X) :
    weilTestPointsEquiv k l G T x = (F).map x ≫ (ev).hom.hom := rfl

@[reassoc]
theorem weilTestPointsEquiv_naturality {T U : Over (Spec Rk)} (f : T ⟶ U) (x : U ⟶ (H).X) :
    weilTestPointsEquiv k l G T (f ≫ x) = (F).map f ≫ weilTestPointsEquiv k l G U x := by
  simp only [weilTestPointsEquiv_apply, Functor.map_comp, Category.assoc]

/-- On the terminal test the evaluation equivalence agrees with the rational-point
comparison. -/
theorem weilTestPointsEquiv_rational (g : rationalPoints H) :
    (preservesTerminalIso F).inv ≫ weilTestPointsEquiv k l G _ g =
      weilRationalPointsEquiv k l G g := by
  have hg : (preservesTerminalIso F).inv ≫ (F).map g = baseChangeBasePoint b H g := by
    apply (GroupScheme.baseChangeBasePointsEquiv b H).injective
    apply Over.OverMorphism.ext
    rw [GroupScheme.baseChangeBasePointsEquiv_left, GroupScheme.baseChangeBasePointsEquiv_left]
    rw [baseChangeBasePoint_fst]
    change ((preservesTerminalIso F).inv.left ≫
      pullback.lift (pullback.fst (𝟙 _) b ≫ g.left) (pullback.snd _ _) _) ≫
        pullback.fst (H).X.hom b = b ≫ g.left
    rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
    congr 1
    have h := Over.w (preservesTerminalIso F).inv
    change (preservesTerminalIso F).inv.left ≫ pullback.snd (𝟙 _) b = 𝟙 _ at h
    rw [← Category.comp_id ((preservesTerminalIso F).inv.left ≫ pullback.fst (𝟙 _) b),
      Category.assoc, pullback.condition, ← Category.assoc, h, Category.id_comp]
  calc
    _ = ((preservesTerminalIso F).inv ≫ (F).map g) ≫ (ev).hom.hom :=
      (Category.assoc _ _ _).symm
    _ = baseChangeBasePoint b H g ≫ (ev).hom.hom := congrArg (· ≫ (ev).hom.hom) hg
    _ = _ := by
      rw [← rationalExtend_eq_baseChangeBasePoint]
      exact weilEvaluation_rationalExtend k l G g

private def weilLiftPointHom {D : GroupScheme (Spec Rk)}
    (f : (GroupScheme.baseChange b).obj D ⟶ G) (T : Over (Spec Rk)) :
    (T ⟶ D.X) →* (T ⟶ (H).X) :=
  (weilTestPointsEquiv k l G T).symm.toMonoidHom.comp
    (((pointsMap f).app (Opposite.op ((F).obj T))).hom.comp (baseChangeTestPointHom b D T))

private theorem weilLiftPointHom_eval {D : GroupScheme (Spec Rk)}
    (f : (GroupScheme.baseChange b).obj D ⟶ G) (T : Over (Spec Rk)) (x : T ⟶ D.X) :
    weilTestPointsEquiv k l G T (weilLiftPointHom k l G f T x) = (F).map x ≫ f.hom.hom := by
  change weilTestPointsEquiv k l G T
      ((weilTestPointsEquiv k l G T).symm (baseChangeTestPointHom b D T x ≫ f.hom.hom)) = _
  rw [MulEquiv.apply_symm_apply, baseChangeTestPointHom_apply]

private theorem weilLiftPointHom_naturality {D : GroupScheme (Spec Rk)}
    (f : (GroupScheme.baseChange b).obj D ⟶ G) {T U : Over (Spec Rk)}
    (a : T ⟶ U) (x : U ⟶ D.X) :
    weilLiftPointHom k l G f T (a ≫ x) = a ≫ weilLiftPointHom k l G f U x := by
  apply (weilTestPointsEquiv k l G T).injective
  rw [weilLiftPointHom_eval, weilTestPointsEquiv_naturality, weilLiftPointHom_eval,
    Functor.map_comp, Category.assoc]

/-- The transpose of a homomorphism from a base-changed group into `G`. -/
def weilLiftHom {D : GroupScheme (Spec Rk)}
    (f : (GroupScheme.baseChange b).obj D ⟶ G) : D ⟶ H :=
  homOfPoints (weilLiftPointHom k l G f) (weilLiftPointHom_naturality k l G f)

/-- Evaluation at the base change recovers the homomorphism that was transposed. -/
theorem weilLiftHom_evaluation {D : GroupScheme (Spec Rk)}
    (f : (GroupScheme.baseChange b).obj D ⟶ G) :
    (GroupScheme.baseChange b).map (weilLiftHom k l G f) ≫ ev = f := by
  apply Grp.hom_ext
  change weilTestPointsEquiv k l G D.X (weilLiftHom k l G f).hom.hom = f.hom.hom
  have hpt : (weilLiftHom k l G f).hom.hom = weilLiftPointHom k l G f D.X (𝟙 D.X) :=
    (Category.id_comp _).symm.trans
      (comp_homOfPoints (weilLiftPointHom k l G f) (weilLiftPointHom_naturality k l G f)
        D.X (𝟙 D.X))
  calc
    _ = weilTestPointsEquiv k l G D.X (weilLiftPointHom k l G f D.X (𝟙 D.X)) :=
      congrArg (weilTestPointsEquiv k l G D.X) hpt
    _ = (F).map (𝟙 D.X) ≫ f.hom.hom := weilLiftPointHom_eval k l G f D.X (𝟙 D.X)
    _ = _ := (congrArg (fun r : (F).obj D.X ⟶ (F).obj D.X => r ≫ f.hom.hom)
      ((F).map_id D.X)).trans (Category.id_comp _)

/-- On rational points the transposed homomorphism is the original homomorphism
applied to the field extension of the point. -/
theorem weilRationalPointsEquiv_weilLiftHom {D : GroupScheme (Spec Rk)}
    (f : (GroupScheme.baseChange b).obj D ⟶ G) (d : rationalPoints D) :
    weilRationalPointsEquiv k l G (rationalPoints.map (weilLiftHom k l G f) d) =
      rationalPoints.map f (rationalExtend k l D d) := by
  rw [← weilEvaluation_rationalExtend, rationalExtend_map]
  have h := congrArg (fun r : (GroupScheme.baseChange b).obj D ⟶ G =>
    rationalPoints.map r (rationalExtend k l D d)) (weilLiftHom_evaluation k l G f)
  simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using h

end Langlands.Geometry.Building
