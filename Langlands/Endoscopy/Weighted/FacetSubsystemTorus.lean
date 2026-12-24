import Langlands.Endoscopy.Weighted.FacetSubsystemPlacement
import Langlands.GroupScheme.Rational.PointContainmentFromDensity
import Langlands.GroupScheme.Rational.MaximalSplitTorusSubgroup
import Langlands.GroupScheme.Rational.SmoothMaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.Reductive.AbsoluteStarAction
import Langlands.AlgebraicGeometry.PointTopology.SmoothSeparablyClosedDensity
import Langlands.AlgebraicGeometry.SmoothReducedBase

/-! # Placing the pinned torus of a same-rank subgroup -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart.Subsystem

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GeometricLie
open scoped CategoryTheory.MonObj RationalLie GeometricLie Classical

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 180000

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
  {j : H ⟶ C.G}

local notation "K" => SeparableClosure F
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
attribute [local instance] Facet.affineBaseChange

open Langlands.AlgebraicGeometry.PointTopology

/-- The chart torus lifted through the closed subgroup, with its maximality there. -/
def torusLift (h : C.Subsystem S j) :
    {iH : C.p.toSplitPinning.torus.toGrp ⟶ (BC).obj H //
      IsMaximalSplitTorus iH ∧ iH ≫ (BC).map j = C.torusIncl} := by
  have hj := h.closed.baseChange (algebraBaseMap F K)
  refine C.isMaximalSplitTorus_torusIncl.lift (F := SubgroupFunctor.range ((BC).map j))
    ⟨hj.mono_overHom, rfl⟩ hj ?_
  have : Smooth C.p.toSplitPinning.torus.toGrp.X.hom := C.p.toSplitPinning.isSplitTorus.smooth
  have : IsReduced C.p.toSplitPinning.torus.toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedBase.isReduced_of_smooth_over_spec
      (CommRingCat.of K) _ C.p.toSplitPinning.torus.toGrp.X.hom
  refine SubgroupFunctor.range_le_of_dense_rationalPoints
    (hasDenseRationalPoints_of_smooth_of_isSepClosed K _) hj ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := h.torus (AffineWeil.sectionsCoeffEquiv K _ x)
  refine ⟨sectionOver K y, ?_⟩
  apply (AffineWeil.sectionsCoeffEquiv K ((BC).obj C.G)).injective
  apply (Lie.affineBaseChangeEquiv F K C.G K).injective
  change Lie.affineBaseChangeEquiv F K C.G K (AffineWeil.sectionsCoeffEquiv K _
      (rationalPoints.map ((BC).map j) (sectionOver K y))) =
    Lie.affineBaseChangeEquiv F K C.G K (AffineWeil.sectionsCoeffEquiv K _
      (rationalPoints.map C.torusIncl x))
  rw [AffineWeil.sectionsCoeffEquiv_target, AffineWeil.sectionsCoeffEquiv_target,
    Lie.affineBaseChangeEquiv_target, sectionOver, MulEquiv.apply_symm_apply,
    MulEquiv.apply_symm_apply, hy, C.point_eq]

/-- Move the torus of any chosen subgroup pinning onto the ambient chart torus. -/
def placementWith (h : C.Subsystem S j) (p : GaloisPinningData F K H) : C.Placement j := by
  have := p.isConnectedReductive.smooth
  have := p.isConnectedReductive.connectedSpace
  let lift := h.torusLift
  have hconj := smoothMaximalSplitTorusConjugacy K ((BC).obj H) _ _
    p.toSplitPinning.inclusion lift.val
    (p.toSplitPinning.isMaximalTorus.isMaximalSplitTorus p.toSplitPinning.isSplitTorus)
    lift.property.1
  let g := hconj.choose
  let e := hconj.choose_spec.choose
  have he : p.toSplitPinning.inclusion ≫ (((BC).obj H).innerIso g).hom = e.hom ≫ lift.val :=
    hconj.choose_spec.choose_spec
  let y := Lie.affineBaseChangeEquiv F K H K (AffineWeil.sectionsCoeffEquiv K _ g)
  have hy : sectionOver K y = g := by
    unfold y
    rw [sectionOver, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  refine ⟨p, y, CommGroupScheme.isoOfGroupIso e.symm, ?_⟩
  change e.inv ≫ p.toSplitPinning.inclusion ≫
    (((BC).obj H).innerIso (sectionOver K y)).hom ≫ (BC).map j = C.torusIncl
  rw [hy, ← Category.assoc p.toSplitPinning.inclusion, he, Category.assoc,
    Iso.inv_hom_id_assoc, lift.property.2]

@[simp] theorem placementWith_p (h : C.Subsystem S j) (p : GaloisPinningData F K H) :
    (h.placementWith p).p = p := rfl

/-- A placement obtained by choosing a pinning over the separable closure. -/
def placement (h : C.Subsystem S j) : C.Placement j :=
  have := h.reductive.smooth
  h.placementWith (GaloisPinningData.ofSeparableClosure h.reductive)

end Langlands.Endoscopy.Weighted.Facet.Chart.Subsystem
