import Langlands.Shimura.PEL.HarrisTaylorCMComplexPointedClasses

/-! # Pointed classes of complex points through a connected chart -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.PointTopology Langlands.AlgebraicGeometry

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
  (q : CMRepresentabilityStatement D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor)
  (φ : AlgebraicClosure F →+* ℂ)

local notation "DisBases" => ComponentwiseAdmissibleCMBaseCategory D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
local notation "chosen" => chosenCMLevelRepresentation D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "overTower" => representedCMOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor chosen
local notation "restrictEmbedding" => φ.comp (algebraMap F (AlgebraicClosure F))
local notation "β" => Spec.map (CommRingCat.ofHom (restrictEmbedding))
local notation "complexTest" => cmHarrisComplexTest D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality φ
local notation "points" => cmHarrisSchemeComplexPoints D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ
local notation "overHomeomorph" => cmHarrisComplexPointsOverHomeomorph D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ
local notation "pointedEquiv" => cmHarrisComplexPointedClassEquiv D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ
local notation "fieldIso" => cmFieldTestClassTowerIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality β
  dualityNaturality polarizationStability compatibility h htor
local notation "dispresheaf" => disconnectedClassTowerPresheaf D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor

/-- The pointed class of a complex point factoring through an arrow `k`
followed by a map `g` to the representing scheme is the field-test
evaluation of the pullback along `k` of the class of `g`. -/
theorem cmHarrisComplexPointedClassEquiv_eq_pullback (V : SmallCMLevel D) (T : DisBases)
    (g : T ⟶ (chosen V).base) (k : complexTest ⟶ T) (p : points V)
    (hp : letI : Algebra F ℂ := (restrictEmbedding).toAlgebra
      (overHomeomorph V p : (complexTest).obj ⟶ ((overTower).obj V)) = k.hom ≫ g.hom) :
    pointedEquiv V p = (fieldIso).hom.app V.obj
      (((dispresheaf).map k.op).app V.obj ((chosen V).represents.hom.app (op T) (ULift.up g))) := by
  let : Algebra F ℂ := (restrictEmbedding).toAlgebra
  have hk : (ObjectProperty.homMk (overHomeomorph V p) : complexTest ⟶ (chosen V).base) =
      k ≫ g := ObjectProperty.hom_ext _ hp
  change (fieldIso).hom.app V.obj ((chosen V).represents.hom.app (op complexTest)
    (ULift.up (ObjectProperty.homMk (overHomeomorph V p)))) = _
  rw [hk]
  have e := ConcreteCategory.congr_hom ((chosen V).represents.hom.naturality k.op)
    (ULift.up g : ULift.{1} (T ⟶ (chosen V).base))
  exact congrArg ((fieldIso).hom.app V.obj) e

local notation "connected" => cmConnectedFieldTest D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality β
local notation "unpull" => unpointedClassTowerPullback D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "component" => componentCMBase D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality
local notation "componentHom" => componentCMBaseHomTo D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "evalIso" => unpointedClassTowerEvaluationIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality compatibility h
  htor

/-- The component of the field test used by the field-test comparison. -/
abbrev fieldTestComponent : _root_.ConnectedComponents (Spec (CommRingCat.of ℂ)) :=
  .mk (Classical.arbitrary _)

/-- The arrow from the field test to the image component of a chart, through
which the class of a complex point is pulled back. -/
def chartComponentArrow (T : DisBases) (k : complexTest ⟶ T)
    (c : _root_.ConnectedComponents T.obj.left)
    (hc : componentMap k.hom.left fieldTestComponent = c) :
    connected ⟶ component T c :=
  (componentCMBaseInclusionIso D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality complexTest (connected).property
      fieldTestComponent).inv ≫
    componentHom k fieldTestComponent c hc

/-- The pointed class of a complex point factoring through a chart `k`
followed by `g` is the evaluation at the identity point of the pullback of
the unpointed class of `g` on the image component. -/
theorem cmHarrisComplexPointedClassEquiv_eq_evaluation (V : SmallCMLevel D) (T : DisBases)
    (g : T ⟶ (chosen V).base) (k : complexTest ⟶ T)
    (c : _root_.ConnectedComponents T.obj.left)
    (hc : componentMap k.hom.left fieldTestComponent = c) (p : points V)
    (hp : letI : Algebra F ℂ := (restrictEmbedding).toAlgebra
      (overHomeomorph V p : (complexTest).obj ⟶ ((overTower).obj V)) = k.hom ≫ g.hom) :
    pointedEquiv V p = (evalIso connected (HarrisGeometricPoint.identity ℂ)).hom.app V.obj
      ((unpull (chartComponentArrow D C preservation composition unitCoherence associativity
          comparison symmetry stability square universality φ T k c hc)).app V.obj
        ((chosen V).represents.hom.app (op T) (ULift.up g) c)) := by
  subst hc
  rw [cmHarrisComplexPointedClassEquiv_eq_pullback D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q φ V T g k p hp]
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app
    (unpointedClassTowerPullback_comp D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor
      (componentHom k fieldTestComponent (componentMap k.hom.left fieldTestComponent) rfl)
      (componentCMBaseInclusionIso D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality complexTest (connected).property
        fieldTestComponent).inv) V.obj)
    ((chosen V).represents.hom.app (op T) (ULift.up g)
      (componentMap k.hom.left fieldTestComponent))
  exact congrArg (fun z => (evalIso connected (HarrisGeometricPoint.identity ℂ)).hom.app V.obj z) e

section Along

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open GroupScheme.Tate (Index)

local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀

variable {S T : Scheme.{0}} [QuasiSeparatedSpace S] [QuasiSeparatedSpace T]
  (b : T ⟶ S) (pS : S ⟶ Spec (.of F)) (qT : T ⟶ Spec (.of F)) (hb : b ≫ pS = qT)
  {Ω : Type} [Field Ω] (t : Spec (.of Ω) ⟶ T)
  (hs : ∀ Y : Cover S, Finite (Fiber (t ≫ b) Y)) (ht : ∀ Y : Cover T, Finite (Fiber t Y))
  (lieS : LieBaseChangeNaturalityStatement S)
  (huS : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(S, ⊤)))
  (huT : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(T, ⊤)))
  [hμfinS : ∀ k : Index (fun _ => True), IsFinite (mu S k.val).X.hom]
  [hμetS : ∀ k : Index (fun _ => True), Etale (mu S k.val).X.hom]
  [hμfinT : ∀ k : Index (fun _ => True), IsFinite (mu T k.val).X.hom]
  [hμetT : ∀ k : Index (fun _ => True), Etale (mu T k.val).X.hom]
  (dualData : ∀ X : PositivePolarizedAction D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := S),
    PositivePullbackDualData D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality b X)
  (addS : PositivePairAdditivity D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := S))
  (addT : PositivePairAdditivity D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := T))

/-- The aligned pullback of a class is the class of the pulled-back
representative, for any presentation of the target structure map. -/
theorem classTowerBaseChangeAlong_classOf {U : HarrisLevel D}
    (x : HarrisLevelData D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality compatibility h (t ≫ b) hs htor huS U)
    (hx : PositiveObjectCondition D C hΦ preservation composition unitCoherence
      associativity comparison symmetry stability square universality
      (D.harrisTaylorReflexStructure C pS) x.1)
    (hn : HarrisNumericalWeilLevel.NumericalObjectCondition D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality L pS x.1) :
    ∃ hx' hn',
      (classTowerBaseChangeAlong D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor b pS qT (t ≫ b) t hb rfl hs ht lieS huS
        huT dualData addS addT).app U
        (HarrisNumericalWeilLevel.classOf D C hΦ preservation composition unitCoherence
          associativity comparison symmetry stability square universality
          (D.harrisTaylorReflexStructure C pS) compatibility h (t ≫ b) hs htor huS addS L pS
          x hx hn) =
      HarrisNumericalWeilLevel.classOf D C hΦ preservation composition unitCoherence
        associativity comparison symmetry stability square universality
        (D.harrisTaylorReflexStructure C qT) compatibility h t ht htor huT addT L qT
        (levelDataBaseChange D C preservation composition unitCoherence associativity
          comparison symmetry stability square universality dualityNaturality
          polarizationStability b compatibility h t ht hs htor huS huT dualData U x) hx' hn' := by
  subst hb
  exact ⟨levelDataBaseChange_objectCondition D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability b compatibility h t ht hs htor huS huT dualData pS lieS x hx,
    HarrisNumericalWeilLevel.levelDataBaseChange_numericalObjectCondition D C preservation
      composition unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability b compatibility h t ht hs htor huS huT dualData
      lieS L pS x hn, rfl⟩

end Along

section Main

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open GroupScheme.Tate (Index)

local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀

/-- The class of `g` on the image component of a chart arrow `k`. -/
abbrev chartClass (V : SmallCMLevel D) (T : DisBases) (g : T ⟶ (chosen V).base)
    (c : _root_.ConnectedComponents T.obj.left) :=
  (chosen V).represents.hom.app (op T) (ULift.up g) c

/-- The map from the field test to the chart component. -/
abbrev chartPoint (T : DisBases) (k : complexTest ⟶ T)
    (c : _root_.ConnectedComponents T.obj.left)
    (hc : componentMap k.hom.left fieldTestComponent = c) :
    Spec (CommRingCat.of ℂ) ⟶ (component T c).obj.left :=
  (chartComponentArrow D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality φ T k c hc).hom.left

/-- **Pointed class of a complex point through a chart.** If the class of `g`
on the image component of a chart arrow `k` is represented, at a geometric
point `a₀`, by a datum `x₀`, then the pointed class of a complex point
factoring through `k` and `g` is the class of the pullback, along the chart
point, of the transport of `x₀` along any fibre-functor path from `a₀`. -/
theorem cmHarrisComplexPointedClassEquiv_eq_classOf (V : SmallCMLevel D) (T : DisBases)
    (g : T ⟶ (chosen V).base) (k : complexTest ⟶ T)
    (c : _root_.ConnectedComponents T.obj.left)
    (hc : componentMap k.hom.left fieldTestComponent = c) (p : points V)
    (hp : letI : Algebra F ℂ := (restrictEmbedding).toAlgebra
      (overHomeomorph V p : (complexTest).obj ⟶ ((overTower).obj V)) = k.hom ≫ g.hom)
    (a₀ : HarrisGeometricPoint (component T c).obj.left)
    (x₀ : HarrisLevelData D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality compatibility h a₀.hom a₀.finiteFibers htor
      (component T c).property.torsionUnits V.obj)
    (hx : PositiveObjectCondition D C hΦ preservation composition unitCoherence
      associativity comparison symmetry stability square universality
      (D.harrisTaylorReflexStructure C
        (component T c).obj.hom) x₀.1)
    (hn : HarrisNumericalWeilLevel.NumericalObjectCondition D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality L
      (component T c).obj.hom x₀.1)
    (hZ : (chartClass D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q V T g c).val a₀ =
      HarrisNumericalWeilLevel.classOf D C hΦ preservation composition unitCoherence
        associativity comparison symmetry stability square universality
        (D.harrisTaylorReflexStructure C
          (component T c).obj.hom)
        compatibility h a₀.hom a₀.finiteFibers htor
        (component T c).property.torsionUnits
        (component T c).property.pairAdditivity L
        (component T c).obj.hom x₀ hx hn)
    (α : fiberFunctor a₀.hom a₀.finiteFibers ≅
      fiberFunctor ((HarrisGeometricPoint.identity ℂ).comp
          (chartPoint D C preservation composition unitCoherence associativity comparison
            symmetry stability square universality φ T k c hc)).hom
        ((HarrisGeometricPoint.identity ℂ).comp
          (chartPoint D C preservation composition unitCoherence associativity comparison
            symmetry stability square universality φ T k c hc)).finiteFibers) :
    letI : ∀ k : Index (fun _ => True),
        IsFinite (mu (Spec (CommRingCat.of ℂ)) k.val).X.hom := (connected).property.muFinite
    letI : ∀ k : Index (fun _ => True),
        Etale (mu (Spec (CommRingCat.of ℂ)) k.val).X.hom := (connected).property.muEtale
    ∃ hx' hn', pointedEquiv V p =
      HarrisNumericalWeilLevel.classOf D C hΦ preservation composition unitCoherence
        associativity comparison symmetry stability square universality
        (D.harrisTaylorReflexStructure C (connected).obj.hom) compatibility h
        (HarrisGeometricPoint.identity ℂ).hom (HarrisGeometricPoint.identity ℂ).finiteFibers
        htor (connected).property.torsionUnits (connected).property.pairAdditivity L
        (connected).obj.hom
        (levelDataBaseChange D C preservation composition unitCoherence associativity
          comparison symmetry stability square universality dualityNaturality
          polarizationStability
          (chartPoint D C preservation composition unitCoherence associativity comparison
            symmetry stability square universality φ T k c hc)
          compatibility h (HarrisGeometricPoint.identity ℂ).hom
          (HarrisGeometricPoint.identity ℂ).finiteFibers
          ((HarrisGeometricPoint.identity ℂ).comp
            (chartPoint D C preservation composition unitCoherence associativity comparison
              symmetry stability square universality φ T k c hc)).finiteFibers htor
          (component T c).property.torsionUnits
          (connected).property.torsionUnits
          (unpointedPullbackDualData D C preservation composition unitCoherence associativity
            comparison symmetry stability square universality
            (chartComponentArrow D C preservation composition unitCoherence associativity
              comparison symmetry stability square universality φ T k c hc))
          V.obj
          (HarrisTaylorLieWeilLevel.pointMapRepresentative D C preservation composition
            unitCoherence associativity comparison symmetry stability square universality
            compatibility h htor
            (component T c).property.torsionUnits
            α V.obj x₀))
        hx' hn' := by
  let : ∀ k : Index (fun _ => True), IsFinite (mu (Spec (CommRingCat.of ℂ)) k.val).X.hom :=
    (connected).property.muFinite
  let : ∀ k : Index (fun _ => True), Etale (mu (Spec (CommRingCat.of ℂ)) k.val).X.hom :=
    (connected).property.muEtale
  let B := component T c
  let Z := chartClass D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q V T g c
  let m := chartPoint D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality φ T k c hc
  have h1 : Z.val ((HarrisGeometricPoint.identity ℂ).comp m) =
      (classPointTowerIso D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality B.obj.hom compatibility h htor
        B.property.torsionUnits B.property.pairAdditivity α).hom.app V.obj
        (HarrisNumericalWeilLevel.classOf D C hΦ preservation composition unitCoherence
          associativity comparison symmetry stability square universality
          (D.harrisTaylorReflexStructure C B.obj.hom) compatibility h a₀.hom a₀.finiteFibers
          htor B.property.torsionUnits B.property.pairAdditivity L B.obj.hom x₀ hx hn) := by
    rw [← Z.property a₀ ((HarrisGeometricPoint.identity ℂ).comp m), hZ]
    unfold geometricClassComparison
    rw [classGeometricPointTowerIso_eq_path D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality B.obj.hom compatibility h
      htor B.property.torsionUnits B.property.pairAdditivity α]
    rfl
  obtain ⟨hx', hn', h2⟩ := classTowerBaseChangeAlong_classOf D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor m B.obj.hom (connected).obj.hom
    (Over.w (chartComponentArrow D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality φ T k c hc).hom)
    (HarrisGeometricPoint.identity ℂ).hom
    ((HarrisGeometricPoint.identity ℂ).comp m).finiteFibers
    (HarrisGeometricPoint.identity ℂ).finiteFibers B.property.lieNaturality
    B.property.torsionUnits (connected).property.torsionUnits
    (unpointedPullbackDualData D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality
      (chartComponentArrow D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality φ T k c hc))
    B.property.pairAdditivity (connected).property.pairAdditivity
    (HarrisTaylorLieWeilLevel.pointMapRepresentative D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      compatibility h htor B.property.torsionUnits α V.obj x₀) hx hn
  refine ⟨hx', hn', ?_⟩
  rw [cmHarrisComplexPointedClassEquiv_eq_evaluation D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q φ V T g k c hc p hp]
  exact (congrArg _ h1).trans h2

end Main

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
