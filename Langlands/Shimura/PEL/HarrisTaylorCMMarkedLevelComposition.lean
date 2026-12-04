import Langlands.Shimura.PEL.HarrisTaylorCMMarkedLevelLifting
import Langlands.Shimura.PEL.HarrisTaylorCMWitnessTransport
import Langlands.Shimura.PEL.PolarizedWeilConstantReference

/-! # The canonical composition comparison for normalized level objects -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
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
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  {Ω : Type} [Field Ω]
  (htor : TorsionFiniteEtaleStatement.{0})

section Composition
variable {S T R : Scheme.{0}}
  [QuasiSeparatedSpace S] [QuasiSeparatedSpace T] [QuasiSeparatedSpace R]
  (b : T ⟶ S) (c : R ⟶ T)
  (p : S ⟶ Spec (.of F)) (q : T ⟶ Spec (.of F)) (v : R ⟶ Spec (.of F))
  (s : Spec (.of Ω) ⟶ S) (r : Spec (.of Ω) ⟶ T) (t : Spec (.of Ω) ⟶ R)
  (hp : b ≫ p = q) (hq : c ≫ q = v)
  (hr : r ≫ b = s) (ht : t ≫ c = r)
  (hs : ∀ Y : Cover S, Finite (Fiber s Y))
  (hrfin : ∀ Y : Cover T, Finite (Fiber r Y))
  (htfin : ∀ Y : Cover R, Finite (Fiber t Y))
  (lieS : LieBaseChangeNaturalityStatement S)
  (lieT : LieBaseChangeNaturalityStatement T)
  (huS : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(S, ⊤)))
  (huT : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(T, ⊤)))
  (huR : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(R, ⊤)))
  [hμfinS : ∀ k : Index (fun _ => True), IsFinite (mu S k.val).X.hom]
  [hμetS : ∀ k : Index (fun _ => True), Etale (mu S k.val).X.hom]
  [hμfinT : ∀ k : Index (fun _ => True), IsFinite (mu T k.val).X.hom]
  [hμetT : ∀ k : Index (fun _ => True), Etale (mu T k.val).X.hom]
  [hμfinR : ∀ k : Index (fun _ => True), IsFinite (mu R k.val).X.hom]
  [hμetR : ∀ k : Index (fun _ => True), Etale (mu R k.val).X.hom]
  (dualB : ∀ X : PositivePolarizedAction D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := S),
    PositivePullbackDualData D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality b X)
  (dualC : ∀ X : PositivePolarizedAction D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := T),
    PositivePullbackDualData D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality c X)
  (dualD : ∀ X : PositivePolarizedAction D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := S),
    PositivePullbackDualData D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality (c ≫ b) X)
  (addS : PositivePairAdditivity D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := S))
  (addT : PositivePairAdditivity D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := T))
  (addR : PositivePairAdditivity D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := R))

set_option quotPrecheck false
set_option maxHeartbeats 4200000

local notation "G" => CMLevelGroupoid D C preservation composition unitCoherence associativity
  comparison symmetry stability square universality compatibility h htor
local notation "along" => cmLevelGroupoidPullbackAlong D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality polarizationStability
  compatibility h htor
local notation "cAction" => cmLevelPullbackAlongActionIso D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality polarizationStability
  compatibility h htor
local notation "hd₁" => (Category.assoc c b p).trans ((congrArg (fun k => c ≫ k) hp).trans hq)
local notation "hd₂" => (Category.assoc t c b).symm.trans ((congrArg (fun k => k ≫ b) ht).trans hr)

variable (U : HarrisLevel D)

local notation "GB" => along b p q s r hp hr hs hrfin lieS huS huT dualB addS addT U
local notation "GC" => along c q v r t hq ht hrfin htfin lieT huT huR dualC addT addR U
local notation "GD" => along (c ≫ b) p v s t hd₁ hd₂ hs htfin lieS huS huR dualD addS addR U
local notation "CB" => cAction b p q s r hp hr hs hrfin lieS huS huT dualB addS addT
local notation "CC" => cAction c q v r t hq ht hrfin htfin lieT huT huR dualC addT addR
local notation "CD" => cAction (c ≫ b) p v s t hd₁ hd₂ hs htfin lieS huS huR dualD addS addR
local notation "DataR" => HarrisLevelData D C preservation composition unitCoherence associativity
  comparison symmetry stability square universality compatibility h t htfin htor huR U
local notation "GR" => G v t htfin huR addR U
local notation "levelIso" => PolarizedWeilLevel.levelIso preservation composition unitCoherence associativity
  comparison symmetry stability square universality compatibility h A (D.harrisHodgePELForm C)
  t htfin htor huR addR
local notation "multi" => PolarizedWeilLevel.Multiple preservation composition unitCoherence associativity
  comparison symmetry stability square universality addR

private theorem exists_cmLevelIso_of_representatives {X Y : GR} {u w : DataR} :
    letI := auxiliaryStarRing D C
    ∀ (hu : X.obj.representative = u) (hw : Y.obj.representative = w)
      (e : u.1.actionObj ≅ w.1.actionObj) (a : ℚˣ) (ha : multi u.1 w.1 a e),
    levelIso u.1 w.1 ((hodgeLevelFunctor D C).obj U) a e ha u.2 = w.2 →
    ∃ f : X ≅ Y, f.hom.hom.val =
      eqToIso (congrArg (fun x : DataR => x.1.actionObj) hu) ≪≫ e ≪≫
        (eqToIso (congrArg (fun x : DataR => x.1.actionObj) hw)).symm := by
  intro hu hw e a ha he
  let := auxiliaryStarRing D C
  subst u w
  let f : X ⟶ Y := ObjectProperty.homMk ⟨e, a, ha, he⟩
  refine ⟨asIso f, ?_⟩
  simp only [asIso_hom, eqToIso_refl, Iso.refl_symm, Iso.trans_refl, Iso.refl_trans]
  rfl

/-- The direct-to-successive comparison of normalized level objects has the
canonical underlying rational action isomorphism. -/
theorem exists_cmLevelGroupoid_compIso (X : G p s hs huS addS U) :
    letI := auxiliaryStarRing D C
    ∃ e : (GD).obj X ≅ (GC).obj ((GB).obj X), e.hom.hom.val =
      (CD X).symm ≪≫ RationalAlgebraAction.pullbackCompIso b c X.obj.representative.1.actionObj ≪≫
        (RationalAlgebraAction.pullback c).mapIso (CB X) ≪≫ CC ((GB).obj X) := by
  subst q v s r
  let := auxiliaryStarRing D C
  let hs' : ∀ Y : Cover S, Finite (Fiber (t ≫ (c ≫ b)) Y) := by
    simpa only [Category.assoc] using hs
  let u := X.obj.representative
  let d := levelDataBaseChangeCompIso D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    b c compatibility h t htfin hrfin hs hs' htor huS huT huR dualB dualC dualD U u
  let hd := levelDataBaseChange_comp_multiple D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    b c compatibility h t htfin hrfin hs hs' htor huS huT huR dualB dualC dualD addR U u
  have hw := levelDataBaseChange_comp_witness D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    b c compatibility h t htfin hrfin hs hs' htor huS huT huR dualB dualC dualD addR U u
  have hD := cmLevelPullbackAlong_representative_eq D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability compatibility
    h htor (c ≫ b) p (c ≫ b ≫ p) ((t ≫ c) ≫ b) t (Category.assoc c b p) (Category.assoc t c b).symm
    hs htfin lieS huS huR dualD addS addR X hs'
  let Xd := (along (c ≫ b) p (c ≫ b ≫ p) ((t ≫ c) ≫ b) t
    (Category.assoc c b p) (Category.assoc t c b).symm hs htfin lieS huS huR dualD addS addR U).obj X
  let Xb := (along b p (b ≫ p) ((t ≫ c) ≫ b) (t ≫ c) rfl rfl
    hs hrfin lieS huS huT dualB addS addT U).obj X
  let Xc := (along c (b ≫ p) (c ≫ b ≫ p) (t ≫ c) t rfl rfl
    hrfin htfin lieT huT huR dualC addT addR U).obj Xb
  obtain ⟨e, hE⟩ := exists_cmLevelIso_of_representatives D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality compatibility h htor
    (c ≫ b ≫ p) t htfin huR addR U (X := Xd) (Y := Xc) hD rfl d 1 hd hw
  refine ⟨e, hE.trans ?_⟩
  let direct := cAction (c ≫ b) p (c ≫ b ≫ p) ((t ≫ c) ≫ b) t
    (Category.assoc c b p) (Category.assoc t c b).symm hs htfin lieS huS huR dualD addS addR X
  change _ = direct.symm ≪≫ RationalAlgebraAction.pullbackCompIso b c u.1.actionObj ≪≫
    (RationalAlgebraAction.pullback c).mapIso (Iso.refl _) ≪≫ Iso.refl _
  simp only [Functor.mapIso_refl, Iso.refl_trans, Iso.trans_refl, eqToIso_refl, Iso.refl_symm]
  have he := cmLevelPullbackAlong_actionIso_rep D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability compatibility
    h htor (c ≫ b) p (c ≫ b ≫ p) ((t ≫ c) ≫ b) t (Category.assoc c b p) (Category.assoc t c b).symm
    hs htfin lieS huS huR dualD addS addR X hs'
  dsimp only [direct]
  rw [he, Iso.symm_symm_eq]
  simp only [eqToIso_refl, Iso.refl_trans]
  rfl

end Composition

section Pointed

set_option quotPrecheck false

local notation "Bases" => AdmissiblePointedBaseCategory D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality (Ω := Ω)
local notation "groupoid" => CMPointedLevelGroupoid D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor
local notation "pull" => cmPointedLevelGroupoidPullback D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality polarizationStability
  compatibility h htor
local notation "duals" => pointedPullbackDualData D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality
local notation "baseMap" f => (f).hom.right.left

variable {X Y Z : AdmissiblePointedBaseCategory D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality (Ω := Ω)} (U : HarrisLevel D)

/-- Compatibility of the aligned pointed pullback with the ordinary rational action. -/
abbrev cmPointedPullbackActionIso (f : Y ⟶ X) (x : groupoid X U) :
    letI := auxiliaryStarRing D C
    (RationalAlgebraAction.pullback (baseMap f)).obj x.obj.representative.1.actionObj ≅
      ((pull f U).obj x).obj.representative.1.actionObj :=
  cmLevelPullbackAlongActionIso D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality dualityNaturality polarizationStability compatibility h htor
    (baseMap f) X.obj.right.hom Y.obj.right.hom X.obj.hom Y.obj.hom (Over.w f.hom.right)
    (StructuredArrow.w f.hom) X.property.finiteFibers Y.property.finiteFibers X.property.lieNaturality
    X.property.torsionUnits Y.property.torsionUnits (duals f) X.property.pairAdditivity
    Y.property.pairAdditivity x

local notation "act" => cmPointedPullbackActionIso D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality polarizationStability
  compatibility h htor U

/-- Compatibility of the aligned pointed pullback with the ordinary abelian scheme. -/
abbrev cmPointedPullbackAbelianIso (f : Y ⟶ X) (x : groupoid X U) :
    letI := auxiliaryStarRing D C
    (AbelianScheme.baseChange (baseMap f)).obj x.obj.representative.1.actionObj.abelianScheme ≅
      ((pull f U).obj x).obj.representative.1.actionObj.abelianScheme :=
  cmLevelPullbackAlongAbelianIso D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality dualityNaturality polarizationStability compatibility h htor
    (baseMap f) X.obj.right.hom Y.obj.right.hom X.obj.hom Y.obj.hom (Over.w f.hom.right)
    (StructuredArrow.w f.hom) X.property.finiteFibers Y.property.finiteFibers X.property.lieNaturality
    X.property.torsionUnits Y.property.torsionUnits (duals f) X.property.pairAdditivity
    Y.property.pairAdditivity x

local notation "ab" => cmPointedPullbackAbelianIso D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality polarizationStability
  compatibility h htor U

/-- The rational abelian-scheme marking underlying a pointed level marking. -/
abbrev cmPointedRationalMark (f : Y ⟶ X) {x : groupoid X U} {y : groupoid Y U}
    (m : (pull f U).obj x ≅ y) :
    letI := auxiliaryStarRing D C
    Rationalization.of ((AbelianScheme.baseChange (baseMap f)).obj x.obj.representative.1.actionObj.abelianScheme) ≅
      Rationalization.of y.obj.representative.1.actionObj.abelianScheme :=
  letI := auxiliaryStarRing D C
  RationalAlgebraAction.underlyingIso (act f x ≪≫ m.hom.hom.val)

local notation "mark" => cmPointedRationalMark D C preservation composition unitCoherence associativity
  comparison symmetry stability square universality dualityNaturality polarizationStability compatibility
  h htor U

private theorem pointAb_rationalize (f : Y ⟶ X) (x : groupoid X U) :
    (rationalization Y.obj.right.left).mapIso (ab f x) = RationalAlgebraAction.underlyingIso (act f x) :=
  cmLevelPullbackAlongAbelianIso_rationalize D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability compatibility
    h htor (baseMap f) X.obj.right.hom Y.obj.right.hom X.obj.hom Y.obj.hom (Over.w f.hom.right)
    (StructuredArrow.w f.hom) X.property.finiteFibers Y.property.finiteFibers X.property.lieNaturality
    X.property.torsionUnits Y.property.torsionUnits (duals f) X.property.pairAdditivity
    Y.property.pairAdditivity x

private theorem exists_cmPointedLevel_compIso (f : Y ⟶ X) (g : Z ⟶ Y) (x : groupoid X U) :
    letI := auxiliaryStarRing D C
    ∃ e : (pull (g ≫ f) U).obj x ≅ (pull g U).obj ((pull f U).obj x),
      e.hom.hom.val = (act (g ≫ f) x).symm ≪≫
        RationalAlgebraAction.pullbackCompIso (baseMap f) (baseMap g) x.obj.representative.1.actionObj ≪≫
        (RationalAlgebraAction.pullback (baseMap g)).mapIso (act f x) ≪≫ act g ((pull f U).obj x) :=
  exists_cmLevelGroupoid_compIso D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor (baseMap f) (baseMap g) X.obj.right.hom Y.obj.right.hom Z.obj.right.hom
    X.obj.hom Y.obj.hom Z.obj.hom (Over.w f.hom.right) (Over.w g.hom.right)
    (StructuredArrow.w f.hom) (StructuredArrow.w g.hom) X.property.finiteFibers Y.property.finiteFibers
    Z.property.finiteFibers X.property.lieNaturality Y.property.lieNaturality X.property.torsionUnits
    Y.property.torsionUnits Z.property.torsionUnits (duals f) (duals g) (duals (g ≫ f))
    X.property.pairAdditivity Y.property.pairAdditivity Z.property.pairAdditivity U x

private theorem pointComp_rationalize (f : Y ⟶ X) (g : Z ⟶ Y) (x : groupoid X U) :
    letI := auxiliaryStarRing D C
    (RationalAlgebraAction.forget Z.obj.right.left A).mapIso
      (RationalAlgebraAction.pullbackCompIso (baseMap f) (baseMap g) x.obj.representative.1.actionObj).symm =
    (rationalization Z.obj.right.left).mapIso
      (PolarizedWeilLevel.constantReductionIso (baseMap f) (baseMap g) rfl
        x.obj.representative.1.actionObj.abelianScheme) := by
  let := auxiliaryStarRing D C
  let B := x.obj.representative.1.actionObj.abelianScheme
  change (RationalAlgebraAction.underlyingIso
    (RationalAlgebraAction.pullbackCompIso (baseMap f) (baseMap g) x.obj.representative.1.actionObj)).symm = _
  rw [RationalAlgebraAction.underlyingIso_pullbackCompIso]
  change ((rationalization Z.obj.right.left).mapIso (baseChangeCompIso (baseMap f) (baseMap g) B)).symm = _
  simp only [PolarizedWeilLevel.constantReductionIso, eqToIso_refl, Iso.refl_trans, baseChangeCompNatIso,
    NatIso.ofComponents.app, Functor.mapIso_symm]
  rfl

private theorem underlyingIso_pullback_mapIso {B : Type} [Ring B] [Algebra ℚ B]
    {S S' : Scheme.{0}} (b : S' ⟶ S) {M N : RationalAlgebraAction S B} (i : M ≅ N) :
    RationalAlgebraAction.underlyingIso ((RationalAlgebraAction.pullback b).mapIso i) =
      rationalBaseChangeIso b (RationalAlgebraAction.underlyingIso i) := Iso.ext rfl

private theorem pointAb_pull_rationalize (f : Y ⟶ X) (g : Z ⟶ Y) (x : groupoid X U) :
    letI := auxiliaryStarRing D C
    (RationalAlgebraAction.forget Z.obj.right.left A).mapIso
      ((RationalAlgebraAction.pullback (baseMap g)).mapIso (act f x)) =
    rationalBaseChangeIso (baseMap g) ((rationalization Y.obj.right.left).mapIso (ab f x)) := by
  let := auxiliaryStarRing D C
  exact (underlyingIso_pullback_mapIso (baseMap g) (act f x)).trans
    (congrArg (rationalBaseChangeIso (baseMap g))
      (pointAb_rationalize D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality dualityNaturality polarizationStability compatibility h htor U f x).symm)

set_option maxHeartbeats 1600000 in
/-- The marking on a pointed pullback can be chosen to be the original
marking after the canonical direct-to-successive comparison. -/
theorem exists_cmPointedMark_comp (f : Y ⟶ X) (g : Z ⟶ Y) (d : Z ⟶ X) (hd : g ≫ f = d)
    {x : groupoid X U} {z : groupoid Z U} (m : (pull d U).obj x ≅ z) :
    letI := auxiliaryStarRing D C
    ∃ m' : (pull g U).obj ((pull f U).obj x) ≅ z,
      rationalBaseChangeIso (baseMap g) ((rationalization Y.obj.right.left).mapIso (ab f x)) ≪≫ mark g m' =
      (rationalization Z.obj.right.left).mapIso (PolarizedWeilLevel.constantReductionIso
        (baseMap f) (baseMap g) (congrArg (fun k : Z ⟶ X => baseMap k) hd)
        x.obj.representative.1.actionObj.abelianScheme) ≪≫ mark d m := by
  subst d
  let := auxiliaryStarRing D C
  obtain ⟨e', he⟩ := exists_cmPointedLevel_compIso D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor U f g x
  let m' := e'.symm ≪≫ m
  refine ⟨m', ?_⟩
  let actionZ := cmLevelTargetAction D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality compatibility h htor Z.obj.right.hom Z.obj.hom
    Z.property.finiteFibers Z.property.torsionUnits Z.property.pairAdditivity U
  have hC {A B : groupoid Z U} (c : A ≅ B) : actionZ.mapIso c = c.hom.hom.val :=
    cmLevelTargetAction_mapIso D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality compatibility h htor Z.obj.right.hom Z.obj.hom
      Z.property.finiteFibers Z.property.torsionUnits Z.property.pairAdditivity c
  have hm' : m'.hom.hom.val = (e'.hom.hom.val).symm ≪≫ m.hom.hom.val := by
    rw [← hC m', show m' = e'.symm ≪≫ m from rfl, Functor.mapIso_trans, Functor.mapIso_symm, hC, hC]
  let c := RationalAlgebraAction.pullbackCompIso (baseMap f) (baseMap g) x.obj.representative.1.actionObj
  let v := (RationalAlgebraAction.pullback (baseMap g)).mapIso (act f x)
  let w := act g ((pull f U).obj x)
  let u := act (g ≫ f) x
  have he' : e'.hom.hom.val = u.symm ≪≫ c ≪≫ v ≪≫ w := he
  have hcomp : v ≪≫ w ≪≫ m'.hom.hom.val = c.symm ≪≫ u ≪≫ m.hom.hom.val := by
    rw [hm', he']
    simp only [Iso.trans_symm, Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.symm_symm_eq]
  let forget := RationalAlgebraAction.forget Z.obj.right.left A
  have hA := pointComp_rationalize D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality compatibility h htor U f g x
  have hv := pointAb_pull_rationalize D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality dualityNaturality polarizationStability compatibility h htor U f g x
  calc
    _ = forget.mapIso v ≪≫ forget.mapIso (w ≪≫ m'.hom.hom.val) :=
      congrArg (fun e => e ≪≫ forget.mapIso (w ≪≫ m'.hom.hom.val)) hv.symm
    _ = forget.mapIso (v ≪≫ w ≪≫ m'.hom.hom.val) := (forget.mapIso_trans v _).symm
    _ = forget.mapIso (c.symm ≪≫ u ≪≫ m.hom.hom.val) := congrArg (fun i => forget.mapIso i) hcomp
    _ = forget.mapIso c.symm ≪≫ forget.mapIso (u ≪≫ m.hom.hom.val) := forget.mapIso_trans _ _
    _ = _ := congrArg (fun e => e ≪≫ forget.mapIso (u ≪≫ m.hom.hom.val)) hA

end Pointed

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
