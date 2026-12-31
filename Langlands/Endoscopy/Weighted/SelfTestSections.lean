import Langlands.Endoscopy.Weighted.ClosedDiscDiagram

/-! # Comparing generic sections and their restrictions on the ground field test -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical

namespace Langlands.Ngo.Hitchin.DiscProduct
open FamilyDisc
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

section
variable {S T : Scheme.{u}} (f : T ⟶ S) {H : GroupScheme S} {J : GroupScheme T}
  (e : (baseChange f).obj H ≅ J) {U : Over S} {V : Over T} (i : (Over.map f).obj V ≅ U)

/-- Transport a group section to a new base along isomorphic test schemes. -/
def liftSections : (U ⟶ H.X) ≃* (V ⟶ J.X) :=
  MulEquiv.trans
    { toFun := fun a => i.hom ≫ a
      invFun := fun a => i.inv ≫ a
      left_inv := fun a => by simp
      right_inv := fun a => by simp
      map_mul' := fun a b => MonObj.comp_mul _ a b }
    ((baseChangePointsEquiv f H V).symm.trans (isoPointsEquiv e V))

theorem liftSections_down (a : U ⟶ H.X) :
    baseChangePointsEquiv f H V ((isoPointsEquiv e V).symm (liftSections f e i a)) =
      i.hom ≫ a := by
  simp only [liftSections, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
    MulEquiv.apply_symm_apply]
  rfl

theorem liftSections_restrict [Mono U.hom] {W : Over S} {Z : Over T}
    (j : (Over.map f).obj Z ≅ W) (v : Z ⟶ V) (w : W ⟶ U) (a : U ⟶ H.X) :
    liftSections f e j (w ≫ a) = v ≫ liftSections f e i a := by
  have h : j.hom ≫ w = (Over.map f).map v ≫ i.hom := by
    apply Over.OverMorphism.ext
    apply (cancel_mono U.hom).mp
    exact (Over.w _).trans (Over.w _).symm
  apply (isoPointsEquiv e Z).symm.injective
  apply (baseChangePointsEquiv f H Z).injective
  have he : (isoPointsEquiv e Z).symm (v ≫ liftSections f e i a) =
      v ≫ (isoPointsEquiv e V).symm (liftSections f e i a) := by
    apply (isoPointsEquiv e Z).injective
    rw [MulEquiv.apply_symm_apply, isoPointsEquiv_apply, Category.assoc,
      ← isoPointsEquiv_apply, MulEquiv.apply_symm_apply]
  rw [he, baseChangePointsEquiv_naturality, liftSections_down, liftSections_down,
    ← Category.assoc, h, Category.assoc]

private def genericIso [IsIntegral S] [IsIntegral T] [IsIso f] :
    (Over.map f).obj (Over.mk (T.fromSpecStalk (genericPoint T))) ≅
      Over.mk (S.fromSpecStalk (genericPoint S)) := by
  rw [← genericPoint_eq_of_isOpenImmersion f]
  exact Over.isoMk (asIso (Spec.map (f.stalkMap (genericPoint T))))
    (Scheme.SpecMap_stalkMap_fromSpecStalk f)
end

variable {k : Type u} [Field k] (X : Over (Spec (.of k)))
  [IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom]
local notation "R₀" => CommAlgCat.of k k
local notation "Y₀" => curve X R₀
local notation "f₀" => Over.hom (family X (test R₀))
local notation "η₀" => Over.mk (Scheme.fromSpecStalk X.left (genericPoint X.left))

private local instance : IsIso f₀ := by
  have : IsIso (test R₀).hom := by
    change IsIso (Spec.map (𝟙 (CommRingCat.of k)))
    infer_instance
  exact inferInstanceAs (IsIso (pullback.snd (test R₀).hom X.hom))

private local instance : IsIntegral (Y₀) := IsIntegral.of_isIso (inv f₀)

/-- Identification of the generic tests by the projection from the self-test family. -/
def genericProjection : (Over.map f₀).obj (genericTest X) ≅ η₀ := genericIso f₀

variable {H : GroupScheme X.left} {J : GroupScheme (curve X (CommAlgCat.of k k))}
  (e : (baseChange (family X (test (CommAlgCat.of k k))).hom).obj H ≅ J)

/-- Read rational points on the original curve as rational points on its self-test. -/
def liftRational : (η₀ ⟶ H.X) ≃* (genericTest X ⟶ J.X) :=
  liftSections f₀ e (genericProjection X)

variable [IsAlgClosed k] [IsSeparated X.hom] [NoetherianSpace X.left]
  (δ : ∀ x : X.left, Coordinate X x) (x : BranchSplitting.Closed X.left)
local notation "L₀" => closedDiagram X δ

theorem liftRational_restrict {W : Over X.left} (i : (Over.map f₀).obj ((L₀).puncture x) ≅ W)
    (w : W ⟶ η₀) (a : η₀ ⟶ H.X) :
    liftSections f₀ e i (w ≫ a) = (L₀).field x ≫ liftRational X e a := by
  have : Mono (η₀).hom := inferInstanceAs (Mono (X.left.fromSpecStalk (genericPoint X.left)))
  exact liftSections_restrict f₀ e (genericProjection X) i ((L₀).field x) w a

end Langlands.Ngo.Hitchin.DiscProduct
