import Langlands.Ngo.Hitchin.CartierPointGeneration
import Langlands.AbelianScheme.RegularModel.IntegralCurveDegree
import WeilConjectures.AlgebraicGeometry.Cohomology.DirectImage

/-! # Degree on connected families of line bundles -/

noncomputable section
universe u
open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.Ngo.Hitchin.Multidegree

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] {X : Scheme.{u}}
local notation "Pic" => Langlands.AlgebraicGeometry.Picard.Group
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

section Degree
variable (p : X ⟶ Spec (.of k))

private def deg (a : Pic X) : ℤ := Curve.degree (Over.mk p) (Group.lineBundleRepresentative X a)

private lemma deg_moduleClass (M : X.Modules) [M.IsInvertible] :
    deg p (moduleClass M) = (letI : X.Over (Spec (.of k)) := ⟨p⟩; M.degree k) := by
  let : X.Over (Spec (.of k)) := ⟨p⟩
  exact Scheme.Modules.degree_congr k ((classOf_eq_iff X _ _).mp
    (Group.classOf_representative X (moduleClass M))).some

private lemma moduleClass_rep (a : Pic X) [(Group.lineBundleRepresentative X a).obj.IsInvertible] :
    moduleClass (Group.lineBundleRepresentative X a).obj = a :=
  Group.classOf_lineBundleRepresentative X a

variable [IsIntegral X] [IsProper p] (hd : topologicalKrullDim X ≤ 1)

/-- Degree on the additive Picard group of an integral proper curve. -/
def degreeHom : Pic X →+ ℤ where
  toFun := deg p
  map_zero' := by
    rw [← moduleClass_unit (X := X), deg_moduleClass]
    exact sub_self _
  map_add' a b := by
    let M := Group.lineBundleRepresentative X a
    let N := Group.lineBundleRepresentative X b
    have hM : M.obj.IsInvertible := Curve.invertible (Over.mk p) M
    have hN : N.obj.IsInvertible := Curve.invertible (Over.mk p) N
    have he := deg_moduleClass p (M.obj ⊗ N.obj)
    rw [moduleClass_tensor, moduleClass_rep, moduleClass_rep] at he
    exact he.trans (Langlands.AbelianScheme.integralCurve_degree_tensorObj p hd M.obj N.obj)

lemma degreeHom_moduleClass (M : X.Modules) [M.IsInvertible] :
    degreeHom p hd (moduleClass M) = (letI : X.Over (Spec (.of k)) := ⟨p⟩; M.degree k) :=
  deg_moduleClass p M

lemma degreeHom_classOf (L : LineBundle X) :
    degreeHom p hd L.classOf = Curve.degree (Over.mk p) L := by
  have h : L.obj.IsInvertible := Curve.invertible (Over.mk p) L
  exact deg_moduleClass p L.obj

end Degree

variable (Y : Over (Spec (.of k))) {S : Over (Spec (.of k))}

lemma parameterSquare (s : pt ⟶ S) :
    IsPullback (parameterFiber Y s).left Y.hom (pullback.fst S.hom Y.hom) s.left := by
  refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback S.hom Y.hom).flip
  change IsPullback (pullback.lift _ _ _ ≫ pullback.snd _ _) _ _ _
  rw [pullback.lift_snd, Over.w]
  change IsPullback (𝟙 Y.left) Y.hom Y.hom (𝟙 (Spec (.of k)))
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

private lemma degree_constant [IsProper Y.hom] [ConnectedSpace S.left] (s t : pt ⟶ S)
    (a : Pic (family Y S).left) :
    deg Y.hom (Group.pullback (parameterFiber Y s).left a) =
      deg Y.hom (Group.pullback (parameterFiber Y t).left a) := by
  let L := Group.lineBundleRepresentative (family Y S).left a
  let q := pullback.fst S.hom Y.hom
  have := Scheme.Modules.isGrothendieckAbelian (pullback S.hom Y.hom)
  have hi : L.obj.IsInvertible := Curve.invertible (Over.mk (q ≫ S.hom)) L
  have := Scheme.Modules.IsInvertible.sheafOfModules_isInvertible L.obj
  have : L.obj.IsFiniteLocallyFree := SheafOfModules.IsInvertible.isFiniteLocallyFree L.obj
  have : L.obj.IsFinitePresentation := SheafOfModules.IsFiniteLocallyFree.isFinitePresentation _
  have hc := Scheme.Modules.isLocallyConstant_eulerCharFiber q L.obj
    (Scheme.Modules.isFlatOver_of_isInvertible _ _)
  let c : (Over.mk (𝟙 (Spec (.of k)))).left := IsLocalRing.closedPoint k
  let : Y.left.Over (Spec (.of k)) := ⟨Y.hom⟩
  have ev (r : pt ⟶ S) : deg Y.hom (Group.pullback (parameterFiber Y r).left a) =
      L.obj.eulerCharFiber q (r.left.base c) - Scheme.Modules.eulerChar k
        (SheafOfModules.unit Y.left.ringCatSheaf) := by
    let M := (LineBundle.pullback (parameterFiber Y r).left).obj L
    have hM := Curve.invertible Y M
    have := Scheme.Modules.IsInvertible.isQuasicoherent M.obj
    have he : Group.pullback (parameterFiber Y r).left a = moduleClass M.obj := by
      exact (congrArg (Group.pullback (parameterFiber Y r).left)
        (Group.classOf_lineBundleRepresentative _ a).symm).trans
        (Group.pullback_lineBundle_classOf _ L)
    rw [he, deg_moduleClass]
    exact congrArg (fun z : ℤ => z - Scheme.Modules.eulerChar k (SheafOfModules.unit Y.left.ringCatSheaf))
      ((Scheme.Modules.eulerCharFiber_eq_eulerChar Y.hom M.obj c).symm.trans
        (Scheme.Modules.eulerCharFiber_pullback_of_isPullback q L.obj _ _ _ (parameterSquare Y r) c))
  rw [ev, ev, hc.apply_eq_of_preconnectedSpace (s.left.base c) (t.left.base c)]


/-- Pulling back along a fixed map preserves the relation of occurring in one family. -/
lemma step_pullback (i : X ⟶ Y.left) {a b : Pic Y.left} (h : LineStep Y a b) :
    LineStep (Over.mk (i ≫ Y.hom)) (Group.pullback i a) (Group.pullback i b) := by
  cases h with
  | @family T _ s t L =>
    let V := Over.mk (i ≫ Y.hom)
    let j : (family V T).left ⟶ (family Y T).left :=
      pullback.lift (pullback.fst T.hom (i ≫ Y.hom)) (pullback.snd T.hom (i ≫ Y.hom) ≫ i)
        (by rw [Category.assoc, pullback.condition])
    have e (r : pt ⟶ T) : (parameterFiber V r).left ≫ j = i ≫ (parameterFiber Y r).left := by
      apply pullback.hom_ext
      · simp [j, parameterFiber, V]
      · simp [j, parameterFiber, V]
    have f (r : pt ⟶ T) : Group.pullback i (Group.pullback (parameterFiber Y r).left L) =
        Group.pullback (parameterFiber V r).left (Group.pullback j L) := by
      change ((Group.pullback i).comp (Group.pullback (parameterFiber Y r).left)) L =
        ((Group.pullback (parameterFiber V r).left).comp (Group.pullback j)) L
      rw [← Group.pullback_comp, ← Group.pullback_comp, e]
      rfl
    rw [f, f]
    exact LineStep.family s t _

/-- Pullback degree descends to connected components of the Picard group. -/
def componentDegree (i : X ⟶ Y.left) [IsIntegral X] [IsProper (i ≫ Y.hom)]
    (hd : topologicalKrullDim X ≤ 1) : lineComponents Y →+ ℤ :=
  lineComponentsLift Y ((degreeHom (i ≫ Y.hom) hd).comp (Group.pullback i)) (by
    intro a b h
    suffices ∀ a b, LineStep (Over.mk (i ≫ Y.hom)) a b → deg (i ≫ Y.hom) a = deg (i ≫ Y.hom) b
        from this _ _ (step_pullback Y i h)
    intro a b e
    cases e with
    | family s t L =>
      have : IsProper (Over.mk (i ≫ Y.hom)).hom := inferInstanceAs (IsProper (i ≫ Y.hom))
      exact degree_constant _ s t L)

lemma componentDegree_apply (i : X ⟶ Y.left) [IsIntegral X] [IsProper (i ≫ Y.hom)]
    (hd : topologicalKrullDim X ≤ 1) (a : Pic Y.left) :
    componentDegree Y i hd (lineClass Y a) = degreeHom (i ≫ Y.hom) hd (Group.pullback i a) := rfl

lemma componentDegree_classOf (i : X ⟶ Y.left) [IsIntegral X] [IsProper (i ≫ Y.hom)]
    (hd : topologicalKrullDim X ≤ 1) (L : LineBundle Y.left) :
    componentDegree Y i hd (lineClass Y L.classOf) =
      Curve.degree (Over.mk (i ≫ Y.hom)) ((LineBundle.pullback i).obj L) := by
  rw [componentDegree_apply, Group.pullback_lineBundle_classOf, degreeHom_classOf]

end Langlands.Ngo.Hitchin.Multidegree
