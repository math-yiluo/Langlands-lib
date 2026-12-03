import Langlands.Shimura.PEL.HarrisTaylorCMSublevelConnectedCover
import Langlands.Shimura.PEL.HarrisTaylorCMUniversalPowers
import Langlands.AlgebraicGeometry.FiniteEtale.CoverStabilizerLift
import Langlands.Shimura.PEL.HarrisTaylorCMHeckeSchemes

/-! # Monodromy fixing a sublevel frame orbit fixes a point of the level cover

On a connected component of a represented CM level `U`, let `η` be a frame of the chosen
representative whose `U`-orbit is its level structure, and let `V ≤ U` be a smaller small
level. If an element `σ` of the fundamental group of the component fixes the raw `V`-orbit of
`η`, then the image of `σ` in the fundamental group of the level fixes some geometric point of
the forgetting map from level `V` over the base point. See
`HarrisTaylorCMSublevelFiberMonodromy.md`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open Langlands.AlgebraicGeometry
open GroupScheme.Tate (Index)

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

local notation "Bases" => AdmissibleCMBaseCategory D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "DisBases" => ComponentwiseAdmissibleCMBaseCategory D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
local notation "tower" => unpointedClassTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor
local notation "distower" => disconnectedClassTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  compatibility h htor
local notation "pull" => unpointedClassTowerPullback D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "moduli" => smallLevelClassPresheafTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "baseTower" => representedCMBaseTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "component" => componentCMBase D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality
local notation "componentHom" => componentCMBaseHomTo D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "universalAt" => cmUniversalClass D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor
local notation "pointAt" => cmUniversalComponentPoint D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "representativeAt" => cmUniversalRepresentative D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "levelSubgroup" U => ((hodgeLevelFunctor D C).obj U).toSubgroup
local notation "Hsim" =>
  ScalarExtensionSimilitudes A A (Global.FiniteAdeles ℚ) (D.harrisHodgePELForm C)
local notation "geo" => rationalWeilGeometricTransport
local notation "FrameAt" X:max a:max => Tate.WeilAdelicFrame preservation composition
  unitCoherence associativity comparison symmetry stability (X).hasDual (X).geometry
  (X).inversePoincare (X).evaluation compatibility (X).polarization h (X).actionObj.action A
  (D.harrisHodgePELForm C) a
local notation "rightAt" X:max a:max => Tate.weilAdelicFrameRightAction preservation
  composition unitCoherence associativity comparison symmetry stability (X).hasDual
  (X).geometry (X).inversePoincare (X).evaluation compatibility (X).polarization h
  (X).actionObj.action A (D.harrisHodgePELForm C) a

variable (R : ∀ U : SmallCMLevel D,
  CMLevelRepresentation D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor U)
  (U V : SmallCMLevel D) (hVU : V.obj.subgroup ≤ U.obj.subgroup)
  (c : _root_.ConnectedComponents (R U).base.obj.left)

local notation "π" => ((baseTower R).map (smallCMInclusion D hVU)).hom.left
local notation "Xc" => component (R U).base c
local notation "xbar" => pointAt (R U) c
local notation "rep" => representativeAt (R U) c

/-- **A fixed point of the level cover.** Let `η` be a frame of the chosen representative on
the component `c` of the level `U`, at its chosen geometric point, whose `U`-orbit is the
representative's level structure. If `σ` in the fundamental group of the component fixes the
raw orbit of `η` at the smaller level `V`, then the image of `σ` in the fundamental group of the
level fixes some geometric point of the forgetting map from level `V` over the base point. -/
theorem exists_fiber_fixed_of_sublevelOrbit_fixed [IsFinite π] [Etale π]
    (hs : ∀ Y : Cover (R U).base.obj.left,
      Finite (Fiber ((xbar).hom ≫ componentι (R U).base.obj.left c) Y)) :
    letI := auxiliaryStarRing D C
    letI : MulAction Hsimᵐᵒᵖ (FrameAt (rep).1 (xbar).hom) := rightAt (rep).1 (xbar).hom
    letI : MulAction (FundamentalGroup (xbar).hom (xbar).finiteFibers) (FrameAt (rep).1 (xbar).hom) :=
      Tate.weilAdelicFrameMonodromyAction preservation composition unitCoherence associativity
        comparison symmetry stability compatibility geo (rep).1.hasDual (rep).1.geometry
        (rep).1.inversePoincare (rep).1.evaluation (rep).1.polarization h (rep).1.actionObj.action A
        (D.harrisHodgePELForm C) (xbar).hom (xbar).finiteFibers htor (Xc).property.torsionUnits
    letI : SMulCommClass (FundamentalGroup (xbar).hom (xbar).finiteFibers) Hsimᵐᵒᵖ
        (FrameAt (rep).1 (xbar).hom) :=
      Tate.weilAdelicFrameActionsComm preservation composition unitCoherence associativity
        comparison symmetry stability compatibility geo (rep).1.hasDual (rep).1.geometry
        (rep).1.inversePoincare (rep).1.evaluation (rep).1.polarization h (rep).1.actionObj.action A
        (D.harrisHodgePELForm C) (xbar).hom (xbar).finiteFibers htor (Xc).property.torsionUnits
    ∀ eta : FrameAt (rep).1 (xbar).hom, RightOrbit.mk (levelSubgroup U.obj) eta = (rep).2.val →
      ∀ σ : FundamentalGroup (xbar).hom (xbar).finiteFibers,
        σ • RightOrbit.mk (levelSubgroup V.obj) eta = RightOrbit.mk (levelSubgroup V.obj) eta →
        ∃ y : Fiber ((xbar).hom ≫ componentι (R U).base.obj.left c) (cover π),
          fundamentalGroupMap (componentι (R U).base.obj.left c) (xbar).hom
            ((xbar).hom ≫ componentι (R U).base.obj.left c) rfl (xbar).finiteFibers hs σ • y = y := by
  let := auxiliaryStarRing D C
  have : Module.Finite E A := Module.Finite.of_basis D.totallyRealBasis
  have : Module.Finite ℚ A := Module.Finite.trans E A
  have : IsSimpleRing A := D.simple
  let := rightAt (rep).1 (xbar).hom
  let := Tate.weilAdelicFrameMonodromyAction preservation composition unitCoherence
    associativity comparison symmetry stability compatibility geo (rep).1.hasDual (rep).1.geometry
    (rep).1.inversePoincare (rep).1.evaluation (rep).1.polarization h (rep).1.actionObj.action A
    (D.harrisHodgePELForm C) (xbar).hom (xbar).finiteFibers htor (Xc).property.torsionUnits
  let := Tate.weilAdelicFrameActionsComm preservation composition unitCoherence associativity
    comparison symmetry stability compatibility geo (rep).1.hasDual (rep).1.geometry
    (rep).1.inversePoincare (rep).1.evaluation (rep).1.polarization h (rep).1.actionObj.action A
    (D.harrisHodgePELForm C) (xbar).hom (xbar).finiteFibers htor (Xc).property.torsionUnits
  intro eta heta σ hσ
  let s0 := xbar
  let K := (hodgeLevelFunctor D C).obj U.obj
  let K' := (hodgeLevelFunctor D C).obj V.obj
  have hfixU : RightOrbit.mk K.toSubgroup eta ∈
      MulAction.fixedPoints (FundamentalGroup s0.hom s0.finiteFibers)
        (RightOrbit (FrameAt (rep).1 s0.hom) K.toSubgroup) := by
    change RightOrbit.mk (levelSubgroup U.obj) eta ∈ _
    rw [heta]
    exact (rep).2.property
  let σinv := (D.harrisHodgePELAlgebra C).toSecondKindInvolution.rationalInvolution
  let Y : Cover (Xc).obj.left := Tate.weilAdelicFrameOrbitCover preservation composition
    unitCoherence associativity comparison symmetry stability compatibility (rep).1.hasDual
    (rep).1.geometry (rep).1.inversePoincare (rep).1.evaluation (rep).1.polarization h
    (rep).1.actionObj.action A (D.harrisHodgePELForm C) s0.hom σinv
    (hodgeRationalPELConditions D C) s0.finiteFibers htor (Xc).property.torsionUnits eta K K'
    hfixU (RightOrbit.mk K'.toSubgroup eta)
  let y0 : Fiber s0.hom Y := Tate.weilAdelicFrameOrbitCoverPoint preservation composition
    unitCoherence associativity comparison symmetry stability compatibility (rep).1.hasDual
    (rep).1.geometry (rep).1.inversePoincare (rep).1.evaluation (rep).1.polarization h
    (rep).1.actionObj.action A (D.harrisHodgePELForm C) s0.hom σinv
    (hodgeRationalPELConditions D C) s0.finiteFibers htor (Xc).property.torsionUnits eta K K'
    hfixU (RightOrbit.mk K'.toSubgroup eta)
  -- `σ` fixes the distinguished lift `y0`.
  have hy0 : σ • y0 = y0 := by
    let e := Tate.weilAdelicFrameOrbitCoverFiberEquiv preservation composition
      unitCoherence associativity comparison symmetry stability compatibility (rep).1.hasDual
      (rep).1.geometry (rep).1.inversePoincare (rep).1.evaluation (rep).1.polarization h
      (rep).1.actionObj.action A (D.harrisHodgePELForm C) s0.hom σinv
      (hodgeRationalPELConditions D C) s0.finiteFibers htor (Xc).property.torsionUnits eta
      K K' hfixU (RightOrbit.mk K'.toSubgroup eta)
    have hp : (e y0).val = RightOrbit.mk K'.toSubgroup eta :=
      Tate.weilAdelicFrameOrbitCoverFiberEquiv_point preservation composition
        unitCoherence associativity comparison symmetry stability compatibility (rep).1.hasDual
        (rep).1.geometry (rep).1.inversePoincare (rep).1.evaluation (rep).1.polarization h
        (rep).1.actionObj.action A (D.harrisHodgePELForm C) s0.hom σinv
        (hodgeRationalPELConditions D C) s0.finiteFibers htor (Xc).property.torsionUnits eta
        K K' hfixU (RightOrbit.mk K'.toSubgroup eta)
    apply e.injective
    apply Subtype.ext
    rw [Tate.weilAdelicFrameOrbitCoverFiberEquiv_smul preservation composition
      unitCoherence associativity comparison symmetry stability compatibility (rep).1.hasDual
      (rep).1.geometry (rep).1.inversePoincare (rep).1.evaluation (rep).1.polarization h
      (rep).1.actionObj.action A (D.harrisHodgePELForm C) s0.hom σinv
      (hodgeRationalPELConditions D C) s0.finiteFibers htor (Xc).property.torsionUnits eta
      K K' hfixU (RightOrbit.mk K'.toSubgroup eta)]
    change σ • (e y0).val = (e y0).val
    rw [hp]
    exact hσ
  -- The component of the orbit cover through `y0`, as a finite étale cover of the component.
  have : IsLocallyNoetherian Y.obj.left := LocallyOfFiniteType.isLocallyNoetherian Y.obj.hom
  let y0l : Spec (.of s0.Ω) ⟶ Y.obj.left := y0.left
  let c0 : _root_.ConnectedComponents Y.obj.left := _root_.ConnectedComponents.mk (y0l default)
  have : IsClosedImmersion (componentι Y.obj.left c0) :=
    componentι_isClosedImmersion Y.obj.left c0
  let Z : Cover (Xc).obj.left := cover (componentι Y.obj.left c0 ≫ Y.obj.hom)
  let th : Spec (.of s0.Ω) ⟶ componentScheme Y.obj.left c0 :=
    IsOpenImmersion.lift (componentι Y.obj.left c0) y0l (range_subset_range_componentι y0l)
  have hthι : th ≫ componentι Y.obj.left c0 = y0l := IsOpenImmersion.lift_fac _ _ _
  have hthZ : th ≫ Z.obj.hom = s0.hom := by
    change th ≫ componentι Y.obj.left c0 ≫ Y.obj.hom = s0.hom
    rw [← Category.assoc, hthι]
    exact Over.w y0
  let z0 : Fiber s0.hom Z := Over.homMk th hthZ
  let m : Z ⟶ Y := ObjectProperty.homMk (Over.homMk (componentι Y.obj.left c0) rfl)
  have hz0m : z0 ≫ m.hom = y0 := Over.OverMorphism.ext hthι
  have hz0 : σ • z0 = z0 := by
    apply Over.OverMorphism.ext
    apply (cancel_mono (componentι Y.obj.left c0)).mp
    have hn := congrArg CommaMorphism.left (smul_naturality s0.hom s0.finiteFibers m σ z0)
    rw [hz0m, hy0] at hn
    exact hn.symm.trans hthι.symm
  -- The component as a connected admissible base over the component of the level.
  let Ybar : Over (Spec (.of F)) := Over.mk (Y.obj.hom ≫ (Xc).obj.hom)
  have : IsLocallyNoetherian Ybar.left := inferInstanceAs (IsLocallyNoetherian Y.obj.left)
  let T : Bases := ⟨componentCMOver Ybar c0,
    (componentwiseAdmissibleCMBase_of_relativeDual D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality
      relativeDualSchemeExistence relativeDualSchemeGeometry Ybar).components c0⟩
  let f : T ⟶ Xc := ObjectProperty.homMk (Over.homMk (componentι Y.obj.left c0 ≫ Y.obj.hom) (by
    change (componentι Y.obj.left c0 ≫ Y.obj.hom) ≫ (Xc).obj.hom =
      componentι Y.obj.left c0 ≫ Y.obj.hom ≫ (Xc).obj.hom
    rw [Category.assoc]))
  have hfleft : f.hom.left = Z.obj.hom := rfl
  let t : HarrisGeometricPoint T.obj.left := { Ω := s0.Ω, hom := th }
  have hth : t.hom ≫ f.hom.left = s0.hom := hthZ
  have hfix : ∀ σ' : FundamentalGroup t.hom t.finiteFibers,
      fundamentalGroupMap f.hom.left t.hom s0.hom hth t.finiteFibers s0.finiteFibers σ' •
        RightOrbit.mk K'.toSubgroup eta = RightOrbit.mk K'.toSubgroup eta := by
    intro σ'
    apply Tate.weilAdelicFrameOrbitCoverPoint_smul_eq preservation composition unitCoherence
      associativity comparison symmetry stability compatibility (rep).1.hasDual (rep).1.geometry
      (rep).1.inversePoincare (rep).1.evaluation (rep).1.polarization h (rep).1.actionObj.action A
      (D.harrisHodgePELForm C) s0.hom σinv (hodgeRationalPELConditions D C) s0.finiteFibers
      htor (Xc).property.torsionUnits eta K K' hfixU (RightOrbit.mk K'.toSubgroup eta)
    exact fundamentalGroupMap_smul_eq_of_factor f.hom.left t.hom s0.hom hth t.finiteFibers
      s0.finiteFibers y0 (componentι Y.obj.left c0) rfl hthι σ'
  -- The pulled universal class lifts to level `V` on the component.
  obtain ⟨w, hw⟩ := unpointedClassTowerPullback_exists_sublevel_of_point D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor f hVU (universalAt (R U) c) t
    s0.hom hth rep
    (cmUniversalComponentRepresentative_good D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor (R U) c xbar)
    (cmUniversalComponentRepresentative_numerical D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor (R U) c xbar)
    (cmUniversalComponentRepresentative_classOf D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor (R U) c xbar).symm eta heta hfix
  -- The class at level `V` is represented by a morphism to the level `V`.
  have : IsLocallyNoetherian T.obj.left :=
    inferInstanceAs (IsLocallyNoetherian (componentScheme Ybar.left c0))
  let T' : DisBases := ⟨T.obj,
    componentwiseAdmissibleCMBase_of_relativeDual D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality
      relativeDualSchemeExistence relativeDualSchemeGeometry T.obj⟩
  have : IsLocallyNoetherian T'.obj.left := T'.property.locallyNoetherian
  have : ConnectedSpace T'.obj.left :=
    inferInstanceAs (ConnectedSpace (componentScheme Ybar.left c0))
  let cT : _root_.ConnectedComponents T'.obj.left := _root_.ConnectedComponents.mk (th default)
  let isoT := disconnectedClassTowerConnectedIso D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor T' T.property cT
  let W : (distower T').obj V.obj := isoT.inv.app V.obj w
  let b' : T' ⟶ (R V).base := ((R V).represents.inv.app (Opposite.op T') W).down
  have hb' : (R V).represents.hom.app (Opposite.op T') (ULift.up b') = W := by
    change ((R V).represents.inv ≫ (R V).represents.hom).app (Opposite.op T') W = W
    rw [Iso.inv_hom_id]
    rfl
  have hcomp : componentMap (f.hom.left ≫ componentι (R U).base.obj.left c) cT = c := by
    rw [componentMap_mk]
    exact (f.hom.left (th default)).2
  let f'' : T' ⟶ (R U).base := ObjectProperty.homMk
    (Over.homMk (f.hom.left ≫ componentι (R U).base.obj.left c) (by
      change (f.hom.left ≫ componentι (R U).base.obj.left c) ≫ (R U).base.obj.hom =
        componentι Y.obj.left c0 ≫ Y.obj.hom ≫ (Xc).obj.hom
      rw [Category.assoc]
      change f.hom.left ≫ (Xc).obj.hom = _
      rw [Over.w f.hom]
      rfl))
  have hhom : componentHom f'' cT c hcomp =
      (componentCMBaseInclusionIso D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality T' T.property cT).hom ≫ f := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    symm
    refine componentHomTo_unique _ _ _ hcomp _ ?_
    change (componentInclusionIso T'.obj.left cT).hom ≫ f.hom.left ≫
        componentι (R U).base.obj.left c = componentι T'.obj.left cT ≫ f''.hom.left
    rw [componentInclusionIso_hom]
    rfl
  have key : b' ≫ (baseTower R).map (smallCMInclusion D hVU) = f'' := by
    apply ULift.up_injective
    apply ((R U).represents.app (Opposite.op T')).toEquiv.injective
    change (R U).represents.hom.app (Opposite.op T')
        (ULift.up (b' ≫ (baseTower R).map (smallCMInclusion D hVU))) =
      (R U).represents.hom.app (Opposite.op T') (ULift.up f'')
    rw [representedCMBaseTower_map_classes D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor R (smallCMInclusion D hVU) T' b', hb']
    funext d
    have hd : d = cT := Subsingleton.elim _ _
    subst hd
    rw [cmUniversalClass_pullback_component D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor (R U) f'' cT c hcomp, hhom,
      ← unpointedClassTowerPullback_comp D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor, NatTrans.comp_app, types_comp_apply,
      ← hw]
    exact ((pull (componentCMBaseInclusionIso D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality T' T.property
      cT).hom).naturality_apply (CompactOpenLevel.inclusion hVU) w).symm
  let b : T.obj.left ⟶ (R V).base.obj.left := b'.hom.left
  have hb : b ≫ π = Z.obj.hom ≫ componentι (R U).base.obj.left c :=
    congrArg (fun k : T' ⟶ (R U).base => k.hom.left) key
  -- The fixed point.
  let y : Fiber (s0.hom ≫ componentι (R U).base.obj.left c) (cover π) :=
    Over.homMk (th ≫ b) (by
      change (th ≫ b) ≫ π = s0.hom ≫ componentι (R U).base.obj.left c
      rw [Category.assoc, hb, ← Category.assoc, hthZ])
  refine ⟨y, ?_⟩
  let σ' := stabilizerLift s0.hom s0.finiteFibers Z z0 t.finiteFibers σ hz0
  have hσ' : fundamentalGroupMap Z.obj.hom th s0.hom hthZ t.finiteFibers s0.finiteFibers σ' =
      σ := fundamentalGroupMap_stabilizerLift s0.hom s0.finiteFibers Z z0 t.finiteFibers σ hz0
  rw [← hσ', ← MonoidHom.comp_apply, ← fundamentalGroupMap_comp]
  exact fundamentalGroupMap_smul_eq_of_factor (Z.obj.hom ≫ componentι (R U).base.obj.left c)
    th (s0.hom ≫ componentι (R U).base.obj.left c) (by rw [← Category.assoc, hthZ])
    t.finiteFibers hs y b hb rfl σ'

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
