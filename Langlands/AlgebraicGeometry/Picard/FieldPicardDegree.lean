import Langlands.AlgebraicGeometry.Picard.RelativePicardPullback
import Langlands.AlgebraicGeometry.Picard.CurveDegreeZeroSections
import Langlands.AlgebraicGeometry.Picard.PicardLineBundleClasses
import Langlands.AlgebraicGeometry.Modules.FieldEulerComparison
import WeilConjectures.AlgebraicGeometry.Picard.Degree
import WeilConjectures.AlgebraicGeometry.Picard.UniversalAdjointSection

/-! # Componentwise degree on a field Picard identity component -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.AlgebraicGeometry.Picard

open Langlands.SchemeModule
open Langlands.AlgebraicGeometry.Modules.DerivedSections

/-- The class of an actual line bundle in the relative Picard sheaf of a field scheme. -/
def fieldPicardClass {K : Type u} [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of K)) (L : LineBundle X) :
    (picardFunctor p).obj.obj (op (Over.mk (𝟙 (Spec (.of K))))) :=
  (toPicardFunctor p).app (op (Over.mk (𝟙 (Spec (.of K)))))
    (Scheme.Pic.map (pullback.fst p (𝟙 _)) L.schemePic)

/-- Restriction of an actual bundle agrees with pullback of its class. -/
theorem relativePicardPullback_fieldPicardClass {K : Type u} [Field K]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (.of K)) (i : Y ⟶ X) (L : LineBundle X) :
    (relativePicardPullback p i).hom.app (op (Over.mk (𝟙 (Spec (.of K)))))
      (fieldPicardClass p L) = fieldPicardClass (i ≫ p) ((LineBundle.pullback i).obj L) := by
  simp only [fieldPicardClass, relativePicardPullback_toPicardFunctor, ← Scheme.Pic.map_comp]
  have h : familyMap p i (Over.mk (𝟙 (Spec (.of K)))) ≫ pullback.fst p (𝟙 _) =
      pullback.fst (i ≫ p) (𝟙 _) ≫ i := pullback.lift_fst _ _ _
  rw [h, Scheme.Pic.map_comp, LineBundle.schemePic_pullback]

/-- Over a field the degree on an actual Picard class is the coherent Euler difference. -/
theorem picardDegree_fieldPicardClass {K : Type u} [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of K)) [IsProper p] (L : LineBundle X) :
    picardDegree p (fieldPicardClass p L) (IsLocalRing.closedPoint K) =
      lineBundleEuler p L - lineBundleEuler p (LineBundle.trivial X) := by
  have : SheafOfModules.IsInvertible L.obj :=
    (isLocallyFreeRankOne_iff_isInvertible _).mp L.property
  have := Scheme.Modules.IsInvertible.of_sheafOfModules L.obj
  have := SheafOfModules.IsFiniteLocallyFree.isFinitePresentation L.obj
  let g := pullback.snd p (𝟙 (Spec (.of K)))
  let q := pullback.fst p (𝟙 (Spec (.of K)))
  let s := IsLocalRing.closedPoint K
  have hsq : IsPullback q g p (𝟙 _) := IsPullback.of_hasPullback _ _
  have hL : picardDegree p (fieldPicardClass p L) s =
      ((Scheme.Modules.pullback q).obj L.obj).eulerCharFiber g s -
        Scheme.Modules.eulerCharFiber (SheafOfModules.unit (pullback p (𝟙 _)).ringCatSheaf) g s := by
    rw [fieldPicardClass, picardDegree_toPicardFunctor, picardPresheafDegree]
    let e : (fromSkeleton _).obj (Scheme.Pic.map q L.schemePic).val ≅
        (Scheme.Modules.pullback q).obj L.obj :=
      fromSkeletonToSkeletonIso _ ≪≫ (Scheme.Modules.pullback q).mapIso L.schemePicIso
    exact congrArg (fun n : ℤ => n - _) (congrFun (Scheme.Modules.eulerCharFiber_congr e g) s)
  have : SheafOfModules.IsInvertible (SheafOfModules.unit X.ringCatSheaf) :=
    SheafOfModules.instIsInvertibleUnit.{u, u, u}
  have : (SheafOfModules.unit X.ringCatSheaf).IsFinitePresentation :=
    SheafOfModules.IsFiniteLocallyFree.isFinitePresentation _
  rw [hL, ← Scheme.Modules.eulerCharFiber_congr (Scheme.Modules.pullbackObjUnitIso q),
    Scheme.Modules.eulerCharFiber_pullback_of_isPullback p L.obj _ _ _ hsq,
    Scheme.Modules.eulerCharFiber_pullback_of_isPullback p (SheafOfModules.unit X.ringCatSheaf)
      _ _ _ hsq]
  have : L.obj.IsQuasicoherent := L.property.isQuasicoherent
  have : (structureModule X).IsQuasicoherent := (LineBundle.trivial X).property.isQuasicoherent
  change L.obj.eulerCharFiber p s - (structureModule X).eulerCharFiber p s = _
  simp only [lineBundleEuler, Scheme.Modules.eulerCharFiber_eq_eulerChar,
    coherentEulerCharacteristic_eq_eulerChar]
  rfl

/-- The degree of pullback to a proper field scheme vanishes on the connected component
through the unit of a represented Picard functor. -/
theorem picardDegree_pullback_eq_zero_of_mem_connectedComponent {K : Type u} [Field K]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (.of K)) (i : Y ⟶ X) [IsProper (i ≫ p)]
    {Q : Over (Spec (.of K))} (r : (picardFunctor p).obj.RepresentableBy Q)
    {x : (picardFunctor p).obj.obj (op (Over.mk (𝟙 (Spec (.of K)))))}
    (hx : (r.homEquiv.symm x).left (IsLocalRing.closedPoint K) ∈ connectedComponent
      ((r.homEquiv.symm (1 : (picardFunctorGrp p).obj (op
        (Over.mk (𝟙 (Spec (.of K))))))).left (IsLocalRing.closedPoint K))) :
    picardDegree (i ≫ p) ((relativePicardPullback p i).hom.app
      (op (Over.mk (𝟙 (Spec (.of K))))) x) (IsLocalRing.closedPoint K) = 0 := by
  let T := Over.mk (𝟙 (Spec (.of K)))
  let c : T.left := IsLocalRing.closedPoint K
  let v : T ⟶ Q := r.homEquiv.symm x
  let e : T ⟶ Q := r.homEquiv.symm (1 : (picardFunctorGrp p).obj (op T))
  let a := (relativePicardPullback p i).hom
  let y := a.app (op Q) (r.homEquiv (𝟙 Q))
  have hEval (b : T ⟶ Q) : picardDegree (i ≫ p) (a.app (op T) (r.homEquiv b)) c =
      picardDegree (i ≫ p) y (b.left c) := by
    have hb : r.homEquiv b = (picardFunctor p).obj.map b.op (r.homEquiv (𝟙 Q)) := by
      simpa only [Category.comp_id] using r.homEquiv_comp b (𝟙 Q)
    rw [hb, a.naturality_apply]
    exact picardDegree_map (i ≫ p) b y c
  have hL := isLocallyConstant_picardDegree (i ≫ p) y
  have hu : picardDegree (i ≫ p) (a.app (op T) (r.homEquiv e)) c = 0 := by
    dsimp only [e]
    rw [Equiv.apply_symm_apply]
    rw [← (toPicardFunctorHom p T).map_one, toPicardFunctorHom_apply]
    change picardDegree (i ≫ p)
      ((relativePicardPullback p i).hom.app (op T)
        ((toPicardFunctor p).app (op T) (1 : (pullback p T.hom).Pic))) c = 0
    rw [relativePicardPullback_toPicardFunctor, Scheme.Pic.map_one, picardDegree_toPicardFunctor,
      picardPresheafDegree, Scheme.Modules.eulerCharFiber_congr Scheme.Pic.oneIso]
    exact sub_self _
  rw [← r.homEquiv.apply_symm_apply x]
  exact (hEval v).trans
    ((hL.apply_eq_of_isPreconnected isPreconnected_connectedComponent hx mem_connectedComponent).trans
      ((hEval e).symm.trans hu))

/-- Every restriction of a bundle in the Picard identity component to an integral closed
subscheme has Euler degree zero. -/
theorem hasZeroEulerRestriction_of_picardIdentity {K : Type u} [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of K)) [IsProper p] {Q : Over (Spec (.of K))}
    (r : (picardFunctor p).obj.RepresentableBy Q) (L : LineBundle X)
    (hL : (r.homEquiv.symm (fieldPicardClass p L)).left (IsLocalRing.closedPoint K) ∈
      connectedComponent ((r.homEquiv.symm (1 : (picardFunctorGrp p).obj (op
        (Over.mk (𝟙 (Spec (.of K))))))).left (IsLocalRing.closedPoint K))) :
    HasZeroEulerRestriction p L := by
  intro Z i _ _
  have h := picardDegree_pullback_eq_zero_of_mem_connectedComponent p i r hL
  rw [relativePicardPullback_fieldPicardClass, picardDegree_fieldPicardClass] at h
  exact sub_eq_zero.mp h

end Langlands.AlgebraicGeometry.Picard
