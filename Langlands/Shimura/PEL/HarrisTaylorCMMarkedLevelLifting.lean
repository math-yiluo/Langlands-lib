import Langlands.Shimura.PEL.HarrisTaylorCMPointedLevelGroupoid
import Langlands.Shimura.PEL.HarrisTaylorCMMultipleClassReduction
import Langlands.AbelianScheme.PolarizedFiniteLevel.RationalDualWitnessPullback
import Langlands.AbelianScheme.BaseChangeSurjectiveRigidity

/-! # Lifting marked polarized Harris levels -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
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

variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

section Alignment

variable {Ω : Type} [Field Ω] {S T : Scheme.{0}} [QuasiSeparatedSpace S] [QuasiSeparatedSpace T]
  (b : T ⟶ S) (p : S ⟶ Spec (.of F)) (q : T ⟶ Spec (.of F))
  (s : Spec (.of Ω) ⟶ S) (t : Spec (.of Ω) ⟶ T) (hp : b ≫ p = q) (hsq : t ≫ b = s)
  (hs : ∀ Y : Cover S, Finite (Fiber s Y)) (ht : ∀ Y : Cover T, Finite (Fiber t Y))
  (lieS : LieBaseChangeNaturalityStatement S)
  (huS : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(S, ⊤)))
  (huT : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(T, ⊤)))
  [∀ k : Index (fun _ => True), IsFinite (mu S k.val).X.hom]
  [∀ k : Index (fun _ => True), Etale (mu S k.val).X.hom]
  [∀ k : Index (fun _ => True), IsFinite (mu T k.val).X.hom]
  [∀ k : Index (fun _ => True), Etale (mu T k.val).X.hom]
  (dualData : ∀ X : PositivePolarizedAction D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := S),
    PositivePullbackDualData D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality b X)
  (addS : PositivePairAdditivity D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality (S := S))
  (addT : PositivePairAdditivity D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality (S := T))

local notation "groupoid" => CMLevelGroupoid D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor
open Langlands.AbelianScheme.PolarizedFiniteLevel

set_option quotPrecheck false

local notation "GS" => groupoid p s hs huS addS
local notation "GT" => groupoid q t ht huT addT
local notation "along" => cmLevelGroupoidPullbackAlong D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor b p q s t hp hsq hs ht lieS
  huS huT dualData addS addT
local notation "Pos" B => PositivePolarizedAction D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality (S := B)
local notation "P" => Prerequisites.mk preservation square universality stability composition
  unitCoherence associativity comparison symmetry dualAbelianBaseChange polarizationBaseChange
local notation "GoodS" => PositiveObjectCondition D C
  (isCMSection_harrisCMSection E (algebraMap L F) τ₀) preservation composition unitCoherence
  associativity comparison symmetry stability square universality (D.harrisTaylorReflexStructure C p)
local notation "NumS" => HarrisNumericalWeilLevel.NumericalObjectCondition D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality L p

variable {U : HarrisLevel D}

/-- The selected dual presentation for the reduction of a level object. -/
abbrev cmMarkedLevelReductionDual (X : Pos S) :
    letI := auxiliaryStarRing D C
    DualWitness ((AbelianScheme.baseChange b).obj X.actionObj.abelianScheme) := by
  letI := auxiliaryStarRing D C
  let W : PositivePullbackDualData D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality b X := dualData X
  exact ⟨W.hasDual, W.geometry, W.inversePoincare, W.evaluation⟩

local notation "W↓" X => cmMarkedLevelReductionDual D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality b dualData X

/-- The underlying action of a normalized change of level base is the actual
pullback action, after the base and pointing triangles. -/
def cmLevelPullbackAlongActionIso (X : GS U) :
    letI := auxiliaryStarRing D C
    (RationalAlgebraAction.pullback b).obj X.obj.representative.1.actionObj ≅
      ((along U).obj X).obj.representative.1.actionObj := by
  subst q s
  exact Iso.refl _

local notation "cAction" => cmLevelPullbackAlongActionIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor b p q s t hp hsq hs ht lieS
  huS huT dualData addS addT

/-- The aligned base change has the underlying actual abelian scheme given
by ordinary pullback. -/
def cmLevelPullbackAlongAbelianIso (X : GS U) :
    letI := auxiliaryStarRing D C
    (AbelianScheme.baseChange b).obj X.obj.representative.1.actionObj.abelianScheme ≅
      ((along U).obj X).obj.representative.1.actionObj.abelianScheme := by
  subst q s
  exact Iso.refl _

theorem cmLevelPullbackAlongAbelianIso_rationalize (X : GS U) :
    (rationalization T).mapIso
      (cmLevelPullbackAlongAbelianIso D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor b p q s t hp hsq hs ht lieS huS huT dualData addS addT X) =
      RationalAlgebraAction.underlyingIso (cAction X) := by
  subst q s
  apply Iso.ext
  rfl

/-- The rational equivariant isomorphism of an actual level marking. -/
def cmLevelUnderlyingMark {X : GS U} {Y : GT U} (m : (along U).obj X ≅ Y) :
    letI := auxiliaryStarRing D C
    (RationalAlgebraAction.pullback b).obj X.obj.representative.1.actionObj ≅
      Y.obj.representative.1.actionObj :=
  letI := auxiliaryStarRing D C
  cAction X ≪≫ m.hom.hom.val

local notation "under" => cmLevelUnderlyingMark D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor b p q s t hp hsq hs ht lieS
  huS huT dualData addS addT

/-- Forget just the level and the multiplier witness of a normalized
level object over the target of an aligned base change. -/
def cmLevelTargetAction (U : HarrisLevel D) : GT U ⥤ RationalAlgebraAction T A := by
  letI := auxiliaryStarRing D C
  exact
    { obj Y := Y.obj.representative.1.actionObj
      map f := f.hom.val.hom
      map_id Y := rfl
      map_comp f g := rfl }

local notation "actionT" => cmLevelTargetAction D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  compatibility h htor q t ht huT addT U

theorem cmLevelTargetAction_mapIso {X Y : GT U} (m : X ≅ Y) :
    letI := auxiliaryStarRing D C
    (actionT).mapIso m = m.hom.hom.val := by
  apply Iso.ext
  rfl

/-- The underlying mark is compatible with composing a change of lift with
the marking of its target. -/
theorem cmLevelUnderlyingMark_comp {X X' : GS U} {Y : GT U}
    (d : X ≅ X') (m : (along U).obj X' ≅ Y) :
    letI := auxiliaryStarRing D C
    under ((along U).mapIso d ≪≫ m) =
      (RationalAlgebraAction.pullback b).mapIso d.hom.hom.val ≪≫ under m := by
  letI := auxiliaryStarRing D C
  subst q s
  change Iso.refl _ ≪≫
      ((RationalAlgebraAction.pullback b).mapIso d.hom.hom.val ≪≫ m.hom.hom.val) =
    (RationalAlgebraAction.pullback b).mapIso d.hom.hom.val ≪≫ Iso.refl _ ≪≫ m.hom.hom.val
  rw [Iso.refl_trans, Iso.refl_trans]

/-- The relative comparison of two marked reductions has the corresponding
underlying isomorphism of rational abelian schemes. -/
theorem cmLevelUnderlyingMark_comp_symm {X X' : GS U} {Y : GT U}
    (m : (along U).obj X ≅ Y) (m' : (along U).obj X' ≅ Y) :
    letI := auxiliaryStarRing D C
    RationalAlgebraAction.underlyingIso (cAction X ≪≫ (m ≪≫ m'.symm).hom.hom.val ≪≫ (cAction X').symm) =
      RationalAlgebraAction.underlyingIso (under m) ≪≫ (RationalAlgebraAction.underlyingIso (under m')).symm := by
  letI := auxiliaryStarRing D C
  rw [← cmLevelTargetAction_mapIso D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality compatibility h htor
    q t ht huT addT (m ≪≫ m'.symm), Functor.mapIso_trans, Functor.mapIso_symm,
    cmLevelTargetAction_mapIso, cmLevelTargetAction_mapIso]
  change (RationalAlgebraAction.forget T A).mapIso
      (cAction X ≪≫ (m.hom.hom.val ≪≫ (m'.hom.hom.val).symm) ≪≫ (cAction X').symm) =
    (RationalAlgebraAction.forget T A).mapIso (cAction X ≪≫ m.hom.hom.val) ≪≫
      ((RationalAlgebraAction.forget T A).mapIso (cAction X' ≪≫ m'.hom.hom.val)).symm
  rw [← Functor.mapIso_symm, ← Functor.mapIso_trans]
  congr 1
  simp only [Iso.trans_symm, Iso.trans_assoc]

/-- The geometric polarization multiplier on the chosen reduction dual. -/
def CMMarkedLevelMultiple (X : Pos S) (Y : Pos T)
    (e : letI := auxiliaryStarRing D C; (RationalAlgebraAction.pullback b).obj X.actionObj ≅ Y.actionObj)
    (a : ℚˣ) : Prop :=
  letI := auxiliaryStarRing D C
  let V := W↓ X
  let WX := X.dualWitness P
  let WY := Y.dualWitness P
  V.rationalPullback P WY (RationalAlgebraAction.underlyingIso e).hom (homToHom0 Y.polarization) =
    (a : ℚ) • homToHom0 (WX.pullbackMap P b V X.polarization)

local notation "Multiple" => CMMarkedLevelMultiple D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality b dualData

/-- A level marking supplies an actual rational polarization similitude on
the common residue base. -/
theorem cmLevelUnderlyingMark_multiple {X : GS U} {Y : GT U} (m : (along U).obj X ≅ Y) :
    letI := auxiliaryStarRing D C
    ∃ a : ℚˣ, Multiple X.obj.representative.1 Y.obj.representative.1 (under m) a := by
  subst q s
  letI := auxiliaryStarRing D C
  obtain ⟨a, ha, _⟩ := m.hom.hom.property
  refine ⟨a, ?_⟩
  change Multiple X.obj.representative.1 Y.obj.representative.1
    (Iso.refl _ ≪≫ m.hom.hom.val) a
  rw [Iso.refl_trans]
  exact ha

/-- The actual level orbits carried by a given normalized polarized action. -/
abbrev cmMarkedLiftLevel (X : Pos S) :=
  letI := auxiliaryStarRing D C
  (PolarizedWeilLevel.levelTower preservation composition unitCoherence associativity comparison
    symmetry stability square universality compatibility h A (D.harrisHodgePELForm C) s hs htor huS
    X).obj ((hodgeLevelFunctor D C).obj U)

local notation "Levels" => cmMarkedLiftLevel D C preservation composition unitCoherence associativity
  comparison symmetry stability square universality compatibility h htor s hs huS (U := U)

/-- A normalized polarized action with a compatible orbit is a level object. -/
def cmMarkedLiftObject (X : Pos S) (hX : GoodS X ∧ NumS X) (v : Levels X) : GS U :=
  letI := auxiliaryStarRing D C
  ⟨⟨⟨X, v⟩⟩, hX⟩

local notation "mkObj" => cmMarkedLiftObject D C preservation composition unitCoherence associativity
  comparison symmetry stability square universality compatibility h htor p s hs huS addS (U := U)

/-- Surjective monodromy extends a specified reduced polarization similitude
to an actual marked level structure on the given lift. -/
theorem exists_cmMarkedLiftLevel (X : Pos S) (hX : GoodS X ∧ NumS X) (Y : GT U) :
    letI := auxiliaryStarRing D C
    ∀ (e : (RationalAlgebraAction.pullback b).obj X.actionObj ≅ Y.obj.representative.1.actionObj)
      (a : ℚˣ), Multiple X Y.obj.representative.1 e a →
      Function.Surjective (fundamentalGroupMap b t s hsq ht hs) →
      ∃ v : Levels X, ∃ m : (along U).obj (mkObj X hX v) ≅ Y, under m = e := by
  intro e a ha hα
  subst q s
  let := auxiliaryStarRing D C
  let := scalarExtensionAlgebraModule A A (Global.FiniteAdeles ℚ)
  let x := Y.obj.representative
  let W := dualData X
  have hFrame : Nonempty (Tate.AdelicFrame X.actionObj.abelianScheme h X.actionObj.action
      ((Global.FiniteAdeles ℚ) ⊗[ℚ] A) (t ≫ b)) := by
    obtain ⟨eta, _⟩ := Quotient.exists_rep x.2.val
    let iso := Tate.adelicFrameIsogeny h ((RationalAlgebraAction.pullback b).obj X.actionObj).action
      x.1.actionObj.action ((Global.FiniteAdeles ℚ) ⊗[ℚ] A) t
      (RationalAlgebraAction.underlyingIso e) (RationalAlgebraAction.intertwines e.hom)
    exact ⟨Tate.adelicFrameBaseChange b X.actionObj.abelianScheme h X.actionObj.action
      ((Global.FiniteAdeles ℚ) ⊗[ℚ] A) t (iso.symm eta.1)⟩
  let Xb := framedPositiveActionBaseChange D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability b X W.hasDual W.geometry W.inversePoincare W.evaluation
    W.dualEndAdditivity h t hFrame
  have hMultiple : PolarizedWeilLevel.Multiple preservation composition unitCoherence
      associativity comparison symmetry stability square universality addT Xb x.1 a e := ha
  let iso := PolarizedWeilLevel.levelIso preservation composition unitCoherence
    associativity comparison symmetry stability square universality compatibility h
    A (D.harrisHodgePELForm C) t ht htor huT addT Xb x.1
    ((hodgeLevelFunctor D C).obj U) a e hMultiple
  obtain ⟨level, hLevel⟩ := framedPositiveActionTowerBaseChange_surjective D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability b compatibility h t ht hs htor huS huT
    X W hα hFrame U (iso.symm x.2)
  let Z := cmMarkedLiftObject D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality compatibility h htor p (t ≫ b) hs huS addS (U := U) X hX level
  let pull := cmLevelGroupoidPullback D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality dualityNaturality polarizationStability b compatibility
    h t ht hs htor huS huT dualData p lieS addS addT U
  let m : pull.obj Z ⟶ Y := ObjectProperty.homMk ⟨e, a, hMultiple,
    (congrArg iso hLevel).trans (iso.apply_symm_apply x.2)⟩
  refine ⟨level, asIso m, ?_⟩
  exact Iso.refl_trans _

private theorem exists_actionIso_of_rationalPullback [Surjective b]
    {X Y : RationalAlgebraAction S A}
    (e : (RationalAlgebraAction.pullback b).obj X ≅ (RationalAlgebraAction.pullback b).obj Y)
    (g : Rationalization.of X.abelianScheme ≅ Rationalization.of Y.abelianScheme)
    (hg : rationalBaseChangeIso b g = RationalAlgebraAction.underlyingIso e) :
    ∃ f : X ≅ Y, (RationalAlgebraAction.pullback b).mapIso f = e := by
  have hg' : rationalBaseChangeHom b g.hom = RationalAlgebraAction.hom0 e.hom := congrArg Iso.hom hg
  have hint (a : A) : comp0 _ _ _ (X.action a).asHom g.hom = comp0 _ _ _ g.hom (Y.action a).asHom := by
    apply rationalBaseChangeIsFaithful_of_surjective b X.abelianScheme Y.abelianScheme
    have h := RationalAlgebraAction.intertwines e.hom a
    change comp0 _ _ _ (rationalBaseChangeHom b (X.action a).asHom) (RationalAlgebraAction.hom0 e.hom) =
      comp0 _ _ _ (RationalAlgebraAction.hom0 e.hom) (rationalBaseChangeHom b (Y.action a).asHom) at h
    rw [← hg'] at h
    exact (rationalBaseChangeHom_comp b (X.action a).asHom g.hom).trans
      (h.trans (rationalBaseChangeHom_comp b g.hom (Y.action a).asHom).symm)
  let f := RationalAlgebraAction.isoMk g hint
  refine ⟨f, Iso.ext (RationalAlgebraAction.hom_ext ?_)⟩
  simpa only [Functor.mapIso_hom, RationalAlgebraAction.hom0_pullback_map,
    RationalAlgebraAction.hom0_isoMk_hom, f] using hg'

/-- The level and polarization of a candidate upstairs isomorphism reflect
from an actual marked level isomorphism of the reductions. -/
theorem cmLevelPullbackAlong_liftIso [Surjective b] {X Y : GS U}
    (e : (along U).obj X ≅ (along U).obj Y) :
    letI := auxiliaryStarRing D C
    ∀ (g : Rationalization.of X.obj.representative.1.actionObj.abelianScheme ≅
        Rationalization.of Y.obj.representative.1.actionObj.abelianScheme),
      rationalBaseChangeIso b g =
        RationalAlgebraAction.underlyingIso (cAction X ≪≫ e.hom.hom.val ≪≫ (cAction Y).symm) →
      ∃ d : X ≅ Y, (along U).mapIso d = e := by
  intro g hg
  subst q s
  letI := auxiliaryStarRing D C
  change rationalBaseChangeIso b g =
    RationalAlgebraAction.underlyingIso (Iso.refl _ ≪≫ e.hom.hom.val ≪≫ Iso.refl _) at hg
  rw [Iso.refl_trans, Iso.trans_refl] at hg
  let u := X.obj.representative
  let v := Y.obj.representative
  let r : (RationalAlgebraAction.pullback b).obj u.1.actionObj ≅
      (RationalAlgebraAction.pullback b).obj v.1.actionObj := e.hom.hom.val
  obtain ⟨f, hf⟩ := exists_actionIso_of_rationalPullback b r g hg
  obtain ⟨a, ha, hLevel⟩ := e.hom.hom.property
  have hb : ∀ (B B' : AbelianScheme S) (r : Hom0 B B'), rationalBaseChangeHom b r = 0 → r = 0 := by
    intro B B' r hr
    apply rationalBaseChangeIsFaithful_of_surjective b B B'
    rwa [map_zero]
  let ub := levelDataBaseChange D C preservation composition unitCoherence associativity comparison symmetry
    stability square universality dualityNaturality polarizationStability b compatibility h t ht hs
    htor huS huT dualData U u
  let vb := levelDataBaseChange D C preservation composition unitCoherence associativity comparison symmetry
    stability square universality dualityNaturality polarizationStability b compatibility h t ht hs
    htor huS huT dualData U v
  let IsWitness (j : ub.1.actionObj ≅ vb.1.actionObj) : Prop :=
    ∃ hj : PolarizedWeilLevel.Multiple preservation composition unitCoherence associativity
      comparison symmetry stability square universality addT ub.1 vb.1 a j,
      PolarizedWeilLevel.levelIso preservation composition unitCoherence associativity comparison
        symmetry stability square universality compatibility h A (D.harrisHodgePELForm C)
        t ht htor huT addT ub.1 vb.1 ((hodgeLevelFunctor D C).obj U) a j hj ub.2 = vb.2
  have hw : IsWitness r := ⟨ha, hLevel⟩
  obtain ⟨hMulT, hLvlT⟩ := (congrArg IsWitness hf).mpr hw
  have hMul := levelDataBaseChange_multiple_reflect D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability b compatibility h t ht hs htor huS huT dualData addS addT hb u v a f
    hMulT
  have hLvl := levelDataBaseChange_reflect D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    b compatibility h t ht hs htor huS huT dualData addS addT u v a f hMul
    hMulT hLvlT
  let d : X ⟶ Y := ObjectProperty.homMk ⟨f, a, hMul, hLvl⟩
  refine ⟨asIso d, ?_⟩
  apply Iso.ext
  apply ObjectProperty.hom_ext
  apply Subtype.ext
  exact hf

local notation "DataT" => HarrisLevelData D C preservation composition unitCoherence associativity
  comparison symmetry stability square universality compatibility h t ht htor huT U

/-- The data underlying an aligned pullback are the actual pulled-back level
data after re-presenting the source point along its specified triangle. -/
def cmLevelPullbackAlongRepresentative (X : GS U)
    (hs' : ∀ Y : Cover S, Finite (Fiber (t ≫ b) Y)) : DataT :=
  letI := auxiliaryStarRing D C
  levelDataBaseChange D C preservation composition unitCoherence associativity comparison symmetry stability
    square universality dualityNaturality polarizationStability b compatibility h t ht hs' htor huS huT
    dualData U (levelDataPointEq D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality compatibility h htor huS hsq.symm hs hs' U X.obj.representative)

local notation "repPull" => cmLevelPullbackAlongRepresentative D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality polarizationStability
  compatibility h htor b p s t hsq hs ht huS huT dualData addS

theorem cmLevelPullbackAlong_representative_eq (X : GS U)
    (hs' : ∀ Y : Cover S, Finite (Fiber (t ≫ b) Y)) :
    letI := auxiliaryStarRing D C
    ((along U).obj X).obj.representative = repPull X hs' := by
  letI := auxiliaryStarRing D C
  subst q s
  have hFinite : hs' = hs := Subsingleton.elim _ _
  subst hs'
  change levelDataBaseChange D C preservation composition unitCoherence associativity comparison symmetry
    stability square universality dualityNaturality polarizationStability b compatibility h t ht hs htor huS huT
    dualData U X.obj.representative = _
  simp only [cmLevelPullbackAlongRepresentative, levelDataPointEq, Tate.weilAdelicLevelPointEq]
  rfl

theorem cmLevelPullbackAlong_actionIso_rep (X : GS U)
    (hs' : ∀ Y : Cover S, Finite (Fiber (t ≫ b) Y)) :
    letI := auxiliaryStarRing D C
    cAction X = (eqToIso (congrArg (fun x : DataT => x.1.actionObj)
      (cmLevelPullbackAlong_representative_eq D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality polarizationStability compatibility
        h htor b p q s t hp hsq hs ht lieS huS huT dualData addS addT X hs'))).symm := by
  subst q s
  change Iso.refl _ = _
  rw [eqToIso_refl, Iso.refl_symm]
  rfl

end Alignment

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
