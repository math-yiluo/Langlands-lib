import Langlands.Shimura.PEL.HarrisComplexPeriodContinuity
import Langlands.Shimura.PEL.HarrisComplexPeriodComparison
import Langlands.AbelianScheme.ComplexPeriodFamiliesProof

/-! # Continuity of the period comparison and the complex uniformization -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme Global
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.GroupScheme HarrisRegularPeriod HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.AlgebraicGeometry.PointTopology
open GroupScheme.Tate (Index)
open Langlands.AlgebraicGeometry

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
  [Module.Finite ℚ A]
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : RationalProfiniteIntegerAdeleComparison)
  (u : ComplexExponentialSystem)
  (hpol : ComplexPolarizationRiemannStatement)
  (hreal : HarrisRealHodgeComparisonStatement D C)
  (hR : ComplexRiemannStatement)
  (harith : HarrisFormArithmeticStatement D)

local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀
set_option quotPrecheck false in
local notation "β" => Spec.map (CommRingCat.ofHom
  ((cmHarrisComplexEmbedding D C).comp (algebraMap F (AlgebraicClosure F))))
local notation "I" => HarrisRegularFormClasses D

variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (htor : TorsionFiniteEtaleStatement.{0})
  (q : CMRepresentabilityStatement D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor)

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

local notation "DisBases" => ComponentwiseAdmissibleCMBaseCategory D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
local notation "chosen" => chosenCMLevelRepresentation D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "overTower" => representedCMOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor chosen
local notation "complexTest" => cmHarrisComplexTest D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  (cmHarrisComplexEmbedding D C)
local notation "points" => cmHarrisSchemeComplexPoints D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q (cmHarrisComplexEmbedding D C)
local notation "overHomeomorph" => cmHarrisComplexPointsOverHomeomorph D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q (cmHarrisComplexEmbedding D C)
local notation "pointedEquiv" => cmHarrisComplexPointedClassEquiv D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q (cmHarrisComplexEmbedding D C)
local notation "component" => componentCMBase D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality
local notation "connected" => cmConnectedFieldTest D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality β
local notation "chartPt" => chartPoint D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality (cmHarrisComplexEmbedding D C)
local notation "chartArrow" => chartComponentArrow D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality (cmHarrisComplexEmbedding D C)
local notation "chartCls" => chartClass D C preservation composition unitCoherence associativity
  comparison symmetry stability square universality dualityNaturality polarizationStability
  compatibility h htor q

local notation "XC" => complexLevelScheme D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q (cmHarrisComplexEmbedding D C)
local notation "SC" => chartFamilyBase D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q (cmHarrisComplexEmbedding D C)
local notation "chartIncl" => chartFamilyInclusion D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q (cmHarrisComplexEmbedding D C)
local notation "chartArr" => chartFamilyArrow D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q (cmHarrisComplexEmbedding D C)
local notation "chartT" => complexChartBase D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q (cmHarrisComplexEmbedding D C)
local notation "chartG" => complexChartMap D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q (cmHarrisComplexEmbedding D C)
local notation "levelHomeo" => complexLevelPointHomeomorph D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q (cmHarrisComplexEmbedding D C)


include u hpol hreal hR harith in
/-- **Continuity of the period comparison.** Every complex point of the
representing scheme at a small level has a neighbourhood, the complex points
of a period neighbourhood in the component of a connected affine chart of its
base change to `ℂ`, embedded openly, on which the period comparison is
continuous. -/
theorem cmHarrisPeriodContinuity :
    CMHarrisPeriodContinuity D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality compatibility h u hpol hreal hR harith
      dualityNaturality polarizationStability htor q := by
  intro V
  let := auxiliaryStarRing D C
  let := cmHarrisSchemeComplexTopology D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q (cmHarrisComplexEmbedding D C) V
  let _ : TopologicalSpace (HarrisRegularFormClasses D) := ⊥
  let : Algebra F ℂ :=
    ((cmHarrisComplexEmbedding D C).comp (algebraMap F (AlgebraicClosure F))).toAlgebra
  let : ∀ X : Over (Spec (CommRingCat.of ℂ)), TopologicalSpace (RationalPoint ℂ X) :=
    fun X => rationalSchemeTopology ℂ X
  rw [continuous_iff_continuousAt]
  intro p₀
  obtain ⟨r', hr'⟩ : ∃ r', r' = levelHomeo V p₀ := ⟨_, rfl⟩
  have : Smooth (XC V).hom := by
    have : Smooth ((chosen V).base.obj.hom) := (chosen V).smooth
    change Smooth (Limits.pullback.snd ((chosen V).base.obj.hom) (Spec.algebraMap F ℂ))
    infer_instance
  have : IsLocallyNoetherian (XC V).left := LocallyOfFiniteType.isLocallyNoetherian (XC V).hom
  let y : (XC V).left := r'.left (IsLocalRing.closedPoint ℂ)
  obtain ⟨U, d, hyU, hUa, hUc, hUs⟩ := exists_connected_affine_chart (XC V).hom y
  let c : _root_.ConnectedComponents U := _root_.ConnectedComponents.mk ⟨y, hyU⟩
  have hrange : Set.range r'.left ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    obtain rfl : x = IsLocalRing.closedPoint ℂ := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
    exact hyU
  let x' : Spec (CommRingCat.of ℂ) ⟶ U.toScheme := IsOpenImmersion.lift U.ι r'.left hrange
  have hx' : x' ≫ U.ι = r'.left := IsOpenImmersion.lift_fac _ _ _
  have hxx : x' ≫ U.ι ≫ (XC V).hom = 𝟙 _ := by
    rw [← Category.assoc, hx']
    exact Over.w r'
  let k := complexChartArrow D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q (cmHarrisComplexEmbedding D C) V U x' hxx
  have hc : componentMap k.hom.left fieldTestComponent = c := by
    have : PreconnectedSpace (chartT V U).obj.left := inferInstanceAs (PreconnectedSpace U)
    exact Subsingleton.elim _ _
  have hpt : chartPt (chartT V U) k c hc ≫ componentι U.toScheme c = x' :=
    chartPoint_comp_componentι D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality (cmHarrisComplexEmbedding D C)
      (chartT V U) k c hc
  let r₀ : RationalPoint ℂ (SC V U c) := Over.homMk (chartPt (chartT V U) k c hc) (by
    change chartPt (chartT V U) k c hc ≫ componentι U.toScheme c ≫ U.ι ≫ (XC V).hom = 𝟙 _
    rw [← Category.assoc, hpt]
    exact hxx)
  have hr₀ : r₀ ≫ chartIncl V U c = r' := by
    apply Over.OverMorphism.ext
    change chartPt (chartT V U) k c hc ≫ componentι U.toScheme c ≫ U.ι = r'.left
    rw [← Category.assoc, hpt, hx']
  have hp₀ : chartComplexPoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀ = p₀ := by
    change (levelHomeo V).symm (r₀ ≫ chartIncl V U c) = p₀
    rw [hr₀, hr', Homeomorph.symm_apply_apply]
  have : IsAffine U.toScheme := hUa
  have hca : IsAffineOpen (componentOpen U.toScheme c) := by
    apply isAffineOpen_of_isClopen
    refine ⟨?_, (componentOpen U.toScheme c).isOpen⟩
    change IsClosed (componentOpen U.toScheme (_root_.ConnectedComponents.mk ⟨y, hyU⟩) : Set U)
    rw [componentOpen_mk]
    exact isClosed_connectedComponent
  have : IsAffine (SC V U c).left := hca
  have hS : SmoothOfRelativeDimension d (SC V U c).hom := by
    have : SmoothOfRelativeDimension d (U.ι ≫ (XC V).hom) := hUs
    have h0 : SmoothOfRelativeDimension (0 + d)
        (componentι U.toScheme c ≫ U.ι ≫ (XC V).hom) := inferInstance
    rw [zero_add] at h0
    exact h0
  have : Smooth (SC V U c).hom := SmoothOfRelativeDimension.smooth d _
  obtain ⟨⟨X₀, o⟩, hx, hn, hq⟩ := HarrisNumericalWeilLevel.classOf_surjective D C hΦ
    preservation composition unitCoherence associativity comparison symmetry stability square
    universality _ compatibility h _ _ htor _ _ L _
    ((chartCls V (chartT V U) (chartG V U) c).val
      (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀))
  obtain ⟨ξ₀, hξ⟩ := Quotient.exists_rep o.1
  obtain ⟨N⟩ := complexPeriodFamilies u (SC V U c) X₀.actionObj.abelianScheme r₀
  have hloc := chart_period_continuous D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality compatibility h u hpol hreal hR harith
    dualityNaturality polarizationStability htor q V U c r₀ X₀ o hx hn hq.symm ξ₀ hξ.symm N hS
  have he : IsOpenEmbedding (fun qq : N.neighborhood =>
      chartComplexPoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c qq.val) :=
    (isOpenEmbedding_complexChartPoints D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q (cmHarrisComplexEmbedding D C) V (chartIncl V U c)).comp
      N.isOpen.isOpenEmbedding_subtypeVal
  rw [← hp₀]
  exact (he.continuousAt_iff (x := ⟨r₀, N.mem⟩)).mp hloc.continuousAt

include u hpol hreal hR harith in
/-- The complex uniformization of the Harris CM tower built from a complex
exponential system, the comparison of polarizations with Riemann forms, the
real Hodge comparison, Riemann's theorem for complex abelian schemes and the
arithmetic of Harris forms: the pointed period comparison with its continuity,
upgraded to homeomorphisms by compactness. -/
def cmHarrisComplexUniformizationOfInputs :
    CMHarrisComplexUniformization D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q :=
  cmHarrisComplexUniformizationOfPointedComparison D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q
    (cmHarrisPointedPeriodComparison D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality compatibility h u hpol hreal hR harith
      dualityNaturality polarizationStability htor q
      (cmHarrisPeriodContinuity D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality compatibility h u hpol hreal hR harith
        dualityNaturality polarizationStability htor q))

include u hpol hreal hR harith in
/-- **Complex uniformization** of the Harris CM tower, from the complex
exponential system, the polarization and Riemann comparisons, the real Hodge
comparison and the arithmetic of Harris forms. -/
theorem cmHarrisComplexUniformization_of_inputs :
    CMHarrisComplexUniformizationStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q :=
  ⟨cmHarrisComplexUniformizationOfInputs D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality compatibility h u hpol
    hreal hR harith dualityNaturality polarizationStability htor q⟩

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
