import Langlands.Shimura.PEL.HarrisComplexPointClasses
import Langlands.AlgebraicGeometry.SmoothConnectedAffineCharts
import Langlands.AlgebraicGeometry.PointTopology.RationalSchemePoints

/-! # Complex charts of the representing schemes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Topology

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

/-- The base change to `ℂ` of the representing scheme at a small level. -/
abbrev complexLevelScheme (V : SmallCMLevel D) : Over (Spec (CommRingCat.of ℂ)) :=
  letI : Algebra F ℂ := (restrictEmbedding).toAlgebra
  ringBaseChange F ℂ ((overTower).obj V)

local notation "XC" => complexLevelScheme D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q φ

/-- The geometric complex points are the complex points of the base change. -/
def complexLevelPointHomeomorph (V : SmallCMLevel D) :
    letI := cmHarrisSchemeComplexTopology D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q φ V
    letI := rationalSchemeTopology ℂ (XC V)
    points V ≃ₜ RationalPoint ℂ (XC V) := by
  letI : Algebra F ℂ := (restrictEmbedding).toAlgebra
  letI := cmHarrisSchemeComplexTopology D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q φ V
  letI := rationalSchemeTopology ℂ (XC V)
  letI : TopologicalSpace (RingPoint F ((overTower).obj V) ℂ) :=
    schemePointTopology F ((overTower).obj V) ℂ
  letI : TopologicalSpace (RingPoint ℂ (XC V) ℂ) := schemePointTopology ℂ (XC V) ℂ
  let e := ringPointBaseChangeEquiv F ℂ ℂ ((overTower).obj V)
  let e' : RingPoint F ((overTower).obj V) ℂ ≃ₜ RingPoint ℂ (XC V) ℂ :=
    { toEquiv := e
      continuous_toFun := continuous_schemePointBaseChangeEquiv F ℂ ℂ ((overTower).obj V)
      continuous_invFun := e.continuous_symm_iff.mpr
        (isOpenMap_schemePointBaseChangeEquiv F ℂ ℂ ((overTower).obj V)) }
  exact ((overHomeomorph V).trans e').trans (rationalSchemePointHomeomorph ℂ (XC V)).symm

/-- The projection to the representing scheme of the complex point attached
to a complex point of the base change. -/
theorem overHomeomorph_complexLevelPointHomeomorph_symm (V : SmallCMLevel D)
    (r : RationalPoint ℂ (XC V)) :
    letI : Algebra F ℂ := (restrictEmbedding).toAlgebra
    letI := cmHarrisSchemeComplexTopology D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q φ V
    letI := rationalSchemeTopology ℂ (XC V)
    ((overHomeomorph V ((complexLevelPointHomeomorph D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality
        dualityNaturality polarizationStability compatibility h htor q φ V).symm r)) :
        (complexTest).obj ⟶ ((overTower).obj V)).left =
      r.left ≫ pullback.fst ((overTower).obj V).hom
        (Spec.algebraMap F ℂ) := by
  let : Algebra F ℂ := (restrictEmbedding).toAlgebra
  let := cmHarrisSchemeComplexTopology D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q φ V
  let := rationalSchemeTopology ℂ (XC V)
  let : TopologicalSpace (RingPoint F ((overTower).obj V) ℂ) :=
    schemePointTopology F ((overTower).obj V) ℂ
  have h1 : (complexLevelPointHomeomorph D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q φ V).symm r =
      (overHomeomorph V).symm ((ringPointBaseChangeEquiv F ℂ ℂ ((overTower).obj V)).symm
        (rationalPointEquiv ℂ (XC V) r)) := rfl
  rw [h1, Homeomorph.apply_symm_apply, ringPointBaseChangeEquiv_symm_left,
    rationalPointEquiv_left]
  rfl

/-- An open subscheme of the base change, as a componentwise admissible base
over the CM field through the embedding. -/
abbrev complexChartBase (V : SmallCMLevel D) (U : (XC V).left.Opens) [IsLocallyNoetherian U] :
    DisBases := by
  have : IsLocallyNoetherian (Over.mk (U.ι ≫ (XC V).hom ≫ β)).left :=
    inferInstanceAs (IsLocallyNoetherian U)
  exact ⟨Over.mk (U.ι ≫ (XC V).hom ≫ β),
    componentwiseAdmissibleCMBase_of_relativeDual D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality
      relativeDualSchemeExistence.{0} relativeDualSchemeGeometry.{0}
      (Over.mk (U.ι ≫ (XC V).hom ≫ β))⟩

/-- The projection of an open chart of the base change to the representing
scheme. -/
def complexChartMap (V : SmallCMLevel D) (U : (XC V).left.Opens) [IsLocallyNoetherian U] :
    complexChartBase D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q φ V U ⟶ (chosen V).base := by
  letI : Algebra F ℂ := (restrictEmbedding).toAlgebra
  exact ObjectProperty.homMk (Over.homMk
    (U.ι ≫ pullback.fst ((overTower).obj V).hom (Spec.algebraMap F ℂ)) (by
      change (U.ι ≫ pullback.fst ((overTower).obj V).hom (Spec.algebraMap F ℂ)) ≫
          ((overTower).obj V).hom =
        U.ι ≫ pullback.snd ((overTower).obj V).hom (Spec.algebraMap F ℂ) ≫ β
      exact (Category.assoc _ _ _).trans
        (congrArg (fun t => U.ι ≫ t) pullback.condition)))

/-- The arrow from the field test given by a complex point of a chart. -/
def complexChartArrow (V : SmallCMLevel D) (U : (XC V).left.Opens) [IsLocallyNoetherian U]
    (x : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hx : x ≫ U.ι ≫ (XC V).hom = 𝟙 _) :
    complexTest ⟶ complexChartBase D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q φ V U :=
  ObjectProperty.homMk (Over.homMk x (by
    change x ≫ U.ι ≫ (XC V).hom ≫ β = β
    rw [← Category.assoc x, ← Category.assoc, Category.assoc x, hx, Category.id_comp]))

/-- The complex point attached to a complex point of a chart factors through
its field-test arrow and the projection of the chart. -/
theorem overHomeomorph_complexChart (V : SmallCMLevel D) (U : (XC V).left.Opens)
    [IsLocallyNoetherian U] (r : RationalPoint ℂ (XC V))
    (x : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hx : x ≫ U.ι ≫ (XC V).hom = 𝟙 _)
    (hxr : x ≫ U.ι = r.left) :
    letI : Algebra F ℂ := (restrictEmbedding).toAlgebra
    letI := cmHarrisSchemeComplexTopology D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q φ V
    letI := rationalSchemeTopology ℂ (XC V)
    (overHomeomorph V ((complexLevelPointHomeomorph D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality
        dualityNaturality polarizationStability compatibility h htor q φ V).symm r) :
        (complexTest).obj ⟶ ((overTower).obj V)) =
      (complexChartArrow D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q φ V U x hx).hom ≫
      (complexChartMap D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q φ V U).hom := by
  apply Over.OverMorphism.ext
  rw [overHomeomorph_complexLevelPointHomeomorph_symm, ← hxr]
  exact Category.assoc _ _ _

/-- An open immersion into the base change gives an open embedding of complex
points into the geometric complex points. -/
theorem isOpenEmbedding_complexChartPoints (V : SmallCMLevel D)
    {S : Over (Spec (CommRingCat.of ℂ))} (j : S ⟶ XC V) [IsOpenImmersion j.left] :
    letI := cmHarrisSchemeComplexTopology D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q φ V
    letI := rationalSchemeTopology ℂ S
    letI := rationalSchemeTopology ℂ (XC V)
    IsOpenEmbedding (fun r : RationalPoint ℂ S =>
      (complexLevelPointHomeomorph D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q φ V).symm (r ≫ j)) := by
  let := cmHarrisSchemeComplexTopology D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q φ V
  let := rationalSchemeTopology ℂ S
  let := rationalSchemeTopology ℂ (XC V)
  exact (complexLevelPointHomeomorph D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q φ V).symm.isOpenEmbedding.comp
      (isOpenEmbedding_rationalSchemePointMap ℂ j)

omit [IsCMField F] [IsScalarTower ℚ F A] in
/-- The chart point of an arrow, followed by the component inclusion, is the
underlying morphism of the arrow. -/
theorem chartPoint_comp_componentι (T : DisBases) (k : complexTest ⟶ T)
    (c : _root_.ConnectedComponents T.obj.left)
    (hc : componentMap k.hom.left fieldTestComponent = c) :
    chartPoint D C preservation composition unitCoherence associativity comparison symmetry
        stability square universality φ T k c hc ≫ componentι T.obj.left c = k.hom.left := by
  have hinv : (componentInclusionIso (Spec (CommRingCat.of ℂ)) fieldTestComponent).inv ≫
      componentι (Spec (CommRingCat.of ℂ)) fieldTestComponent = 𝟙 _ := by
    rw [← componentInclusionIso_hom, Iso.inv_hom_id]
  change ((componentInclusionIso (Spec (CommRingCat.of ℂ)) fieldTestComponent).inv ≫
      componentHomTo k.hom.left fieldTestComponent c hc) ≫ componentι T.obj.left c = _
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun t => (componentInclusionIso (Spec (CommRingCat.of ℂ))
        fieldTestComponent).inv ≫ t) (componentHomTo_ι k.hom.left fieldTestComponent c hc)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun t => t ≫ k.hom.left) hinv).trans (Category.id_comp _))))

/-- The open component of a connected chart, as a scheme over `ℂ`. -/
abbrev chartFamilyBase (V : SmallCMLevel D) (U : (XC V).left.Opens) [IsLocallyNoetherian U]
    (c : _root_.ConnectedComponents U) : Over (Spec (CommRingCat.of ℂ)) :=
  @Over.mk _ _ _
    (componentCMBase D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality
      (complexChartBase D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q φ V U) c).obj.left
    (componentι U.toScheme c ≫ U.ι ≫ (XC V).hom)

/-- The inclusion of the component of a chart into the base change. -/
def chartFamilyInclusion (V : SmallCMLevel D) (U : (XC V).left.Opens) [IsLocallyNoetherian U]
    (c : _root_.ConnectedComponents U) :
    chartFamilyBase D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q φ V U c ⟶ XC V :=
  Over.homMk (componentι U.toScheme c ≫ U.ι) (Category.assoc _ _ _)

instance (V : SmallCMLevel D) (U : (XC V).left.Opens) [IsLocallyNoetherian U]
    (c : _root_.ConnectedComponents U) :
    IsOpenImmersion (chartFamilyInclusion D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q φ V U c).left := by
  change IsOpenImmersion (componentι U.toScheme c ≫ U.ι)
  infer_instance

/-- The field-test arrow of a complex point of the component of a chart. -/
def chartFamilyArrow (V : SmallCMLevel D) (U : (XC V).left.Opens) [IsLocallyNoetherian U]
    (c : _root_.ConnectedComponents U)
    (r : RationalPoint ℂ (chartFamilyBase D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q φ V U c)) :
    complexTest ⟶ complexChartBase D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q φ V U :=
  complexChartArrow D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality dualityNaturality polarizationStability compatibility
    h htor q φ V U (r.left ≫ componentι U.toScheme c)
      ((Category.assoc _ _ _).trans (Over.w r))

/-- The chart point of the arrow of a complex point of a component is the
point itself. -/
theorem chartPoint_chartFamilyArrow (V : SmallCMLevel D) (U : (XC V).left.Opens)
    [IsLocallyNoetherian U] (c : _root_.ConnectedComponents U)
    (r : RationalPoint ℂ (chartFamilyBase D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q φ V U c))
    (hc : componentMap (chartFamilyArrow D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q φ V U c r).hom.left fieldTestComponent = c) :
    chartPoint D C preservation composition unitCoherence associativity comparison symmetry
      stability square universality φ _ (chartFamilyArrow D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality
        dualityNaturality polarizationStability compatibility h htor q φ V U c r) c hc =
      r.left := by
  apply (cancel_mono (componentι U.toScheme c)).mp
  exact chartPoint_comp_componentι D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality φ
    (complexChartBase D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q φ V U)
    (chartFamilyArrow D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q φ V U c r) c hc

/-- The complex point attached to a complex point of a component factors
through its field-test arrow and the projection of the chart. -/
theorem overHomeomorph_chartFamily (V : SmallCMLevel D) (U : (XC V).left.Opens)
    [IsLocallyNoetherian U] (c : _root_.ConnectedComponents U)
    (r : RationalPoint ℂ (chartFamilyBase D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q φ V U c)) :
    letI : Algebra F ℂ := (restrictEmbedding).toAlgebra
    letI := cmHarrisSchemeComplexTopology D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q φ V
    letI := rationalSchemeTopology ℂ (XC V)
    (overHomeomorph V ((complexLevelPointHomeomorph D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality
        dualityNaturality polarizationStability compatibility h htor q φ V).symm
        (r ≫ chartFamilyInclusion D C preservation composition unitCoherence associativity
          comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q φ V U c)) :
        (complexTest).obj ⟶ ((overTower).obj V)) =
      (chartFamilyArrow D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q φ V U c r).hom ≫
      (complexChartMap D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q φ V U).hom :=
  overHomeomorph_complexChart D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q φ V U _ _ _ (Category.assoc _ _ _)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
