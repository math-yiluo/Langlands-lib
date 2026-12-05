import Langlands.Shimura.PEL.HarrisComplexPeriodClassMap
import Langlands.Shimura.PEL.HarrisWeilPeriodIsogeny

/-! # Injectivity of the period class map of numerical classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme Global
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.GroupScheme HarrisRegularPeriod HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.FiniteEtale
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

local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀
set_option quotPrecheck false in
local notation "β" => Spec.map (CommRingCat.ofHom
  ((cmHarrisComplexEmbedding D C).comp (algebraMap F (AlgebraicClosure F))))
local notation "σ" => D.rationalInvolution
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => (Af ⊗[ℚ] A)
set_option quotPrecheck false in
local notation "σf" => (σ).baseChange Af
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
set_option quotPrecheck false in
local notation "ρ" => (σf).underlyingUnit
local notation "ψ" => D.harrisHodgePELForm C
local notation "P" => (fun _ : ℕ => True)
local notation "PObj" => PositivePolarizedAction D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality (S := ComplexBase)
local notation "scalarEquiv" => D.harrisFiniteAdelicScalarExtensionContinuousEquiv
  (D.harrisHodgePELUnit C) (D.harrisHodgePELUnit_skew C)
local notation "Good" => PositiveObjectCondition D C hΦ preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  (D.harrisTaylorReflexStructure C β)

section Representatives

variable (hs : ∀ Y : Cover ComplexBase, Finite (Fiber (𝟙 ComplexBase) Y))
  (htor : TorsionFiniteEtaleStatement.{0})
  (hu : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(ComplexBase, ⊤)))
  [hμfin : ∀ k : Index (fun _ => True), IsFinite (mu ComplexBase k.val).X.hom]
  [hμet : ∀ k : Index (fun _ => True), Etale (mu ComplexBase k.val).X.hom]
  (additivity : PositivePairAdditivity D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := ComplexBase))

local notation "Data" => HarrisLevelData D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h
  (𝟙 ComplexBase) hs htor hu
local notation "NumClasses" => HarrisNumericalWeilLevel.IsoClass D C hΦ preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  (D.harrisTaylorReflexStructure C β) compatibility h (𝟙 ComplexBase) hs htor hu additivity L β
local notation "numSurjective" => HarrisNumericalWeilLevel.classOf_surjective D C hΦ preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  (D.harrisTaylorReflexStructure C β) compatibility h (𝟙 ComplexBase) hs htor hu additivity L β

omit [IsCMField F] in
/-- Representatives with the same period class are related by a polarized
rational isogeny transporting the level orbit of the first to the level
orbit of the second. -/
theorem exists_levelIso_of_dataPeriodClass_eq (hR : ComplexTorusFullFaithfulnessStatement)
    {U : HarrisLevel D} (x y : Data U) (hx : Good x.1) (hy : Good y.1)
    (hxy : dataPeriodClass D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality compatibility h u hpol hreal hs htor hu x hx =
      dataPeriodClass D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality compatibility h u hpol hreal hs htor hu y hy) :
    letI := auxiliaryStarRing D C
    ∃ q : ℚˣ, ∃ e : x.1.actionObj ≅ y.1.actionObj,
      ∃ he : PolarizedWeilLevel.Multiple preservation composition unitCoherence associativity
        comparison symmetry stability square universality additivity x.1 y.1 q e,
      PolarizedWeilLevel.levelIso preservation composition unitCoherence associativity
        comparison symmetry stability square universality compatibility h A ψ
        (𝟙 ComplexBase) hs htor hu additivity x.1 y.1 ((hodgeLevelFunctor D C).obj U) q e he
        x.2 = y.2 := by
  let := auxiliaryStarRing D C
  obtain ⟨X, o, ho⟩ := x
  obtain ⟨Y, o', ho'⟩ := y
  induction o using Quotient.inductionOn with
  | h ηX =>
  induction o' using Quotient.inductionOn with
  | h ηY =>
  obtain ⟨px, hpx⟩ := exists_framePeriod D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality compatibility h u hpol
    hreal X hx ηX
  obtain ⟨py, hpy⟩ := exists_framePeriod D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality compatibility h u hpol
    hreal Y hy ηY
  have hc := ((framePeriodClass_eq_classOf D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality compatibility h u hpol
    hreal (CompactOpenLevel.inverseOpposite U).subgroup X hx ηX _ px hpx).symm.trans
    ((dataPeriodClass_eq D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality compatibility h u hpol hreal hs htor hu
      ⟨X, ⟨Quotient.mk _ ηX, ho⟩⟩ hx ηX rfl).symm.trans
      (hxy.trans (dataPeriodClass_eq D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality compatibility h u hpol hreal hs htor
        hu ⟨Y, ⟨Quotient.mk _ ηY, ho'⟩⟩ hy ηY rfl)))).trans
    (framePeriodClass_eq_classOf D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality compatibility h u hpol hreal
      (CompactOpenLevel.inverseOpposite U).subgroup Y hy ηY _ py hpy)
  obtain ⟨e, he, q, b, hb, hmul, hη⟩ := exists_iso_of_classOf_eq D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality compatibility
    u X.hasDual X.geometry X.inversePoincare X.evaluation Y.hasDual Y.geometry
    Y.inversePoincare Y.evaluation (additivity X Y) X.actionObj.action Y.actionObj.action h hR
    _ (polarizationSign hpol) (polarizationSign_cases hpol) X.polarization _ _
    (polarizationRiemannForm_spec D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality u hpol X) ηX Y.polarization _ _
    (polarizationRiemannForm_spec D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality u hpol Y) ηY px py hpx hpy hc
  have hb' : MulOpposite.op b ∈ U.subgroup := by
    have h' := U.subgroup.inv_mem ((CompactOpenLevel.mem_inverseOpposite U b).mp hb)
    rwa [MulOpposite.op_inv, inv_inv] at h'
  have hk := (hodgeLevelFunctor_obj_mem D C U (MulOpposite.op b)).mpr hb'
  refine ⟨q, RationalAlgebraAction.isoMk e (fun d => he d), hmul, Subtype.ext ?_⟩
  exact Quotient.sound ⟨scalarEquiv (MulOpposite.op b), hk,
    Subtype.ext (LinearEquiv.ext fun z => hη z)⟩

/-- The period class map of numerical classes is injective. -/
theorem numericalPeriodClass_injective (hR : ComplexTorusFullFaithfulnessStatement)
    (U : HarrisLevel D) :
    Function.Injective (numericalPeriodClass D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality compatibility h u hpol
      hreal hs htor hu additivity (U := U)) := by
  intro c c' hcc'
  obtain ⟨x, hx, hn, rfl⟩ := numSurjective c
  obtain ⟨y, hy, hn', rfl⟩ := numSurjective c'
  rw [numericalPeriodClass_classOf D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality compatibility h u hpol hreal hs htor hu
      additivity,
    numericalPeriodClass_classOf D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality compatibility h u hpol hreal hs htor hu
      additivity] at hcc'
  obtain ⟨q, e, he, hxy⟩ := exists_levelIso_of_dataPeriodClass_eq D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality compatibility
    h u hpol hreal hs htor hu additivity hR x y hx hy hcc'
  exact (HarrisNumericalWeilLevel.classOf_eq_iff D C hΦ preservation composition unitCoherence
    associativity comparison symmetry stability square universality
    (D.harrisTaylorReflexStructure C β) compatibility h (𝟙 ComplexBase) hs htor hu additivity
    L β x y hx hy hn hn').mpr ⟨q, e, he, hxy⟩

end Representatives

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
