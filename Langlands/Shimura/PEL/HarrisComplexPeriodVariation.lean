import Langlands.Shimura.PEL.HarrisComplexPeriodClassMap

/-! # Variation of the regular period with the rational frame -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme Global
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.GroupScheme HarrisRegularPeriod HarrisPolarizedWeilLevel
open Langlands.AbelianScheme.ComplexExponentialSystem Langlands.Shimura.RegularHodge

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
local notation "B" => (ℝ ⊗[ℚ] A)
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => (Af ⊗[ℚ] A)
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "ψ" => D.harrisHodgePELForm C
local notation "PObj" => PositivePolarizedAction D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality (S := ComplexBase)
local notation "Good" => PositiveObjectCondition D C hΦ preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  (D.harrisTaylorReflexStructure C β)
local notation "WFrame" => ComplexWeilFrame D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h
local notation "riemann" => polarizationRiemannForm D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality u hpol

omit [IsCMField F] in
include hreal in
/-- Every rational regular frame of a polarized complex action satisfying
the Lie determinant condition, together with a Weil frame, has a regular
period. -/
theorem exists_regularFramePeriod (X : PObj) (hX : Good X) (η : WFrame X)
    (f : letI := auxiliaryStarRing D C; u.RegularPeriodFrame X.actionObj.action) :
    letI := auxiliaryStarRing D C
    ∃ x : HarrisRegularPeriod D C,
      IsWeilFramePeriod D C u X.actionObj.action h f (riemann X) η.1 x :=
  letI := auxiliaryStarRing D C
  exists_weilFramePeriod D C preservation composition unitCoherence associativity comparison
    symmetry stability compatibility u X.hasDual X.geometry X.inversePoincare X.evaluation
    X.actionObj.action h hreal (polarizationSign hpol) (polarizationSign_cases hpol)
    X.polarization f (riemann X)
    (polarizationRiemannForm_spec D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality u hpol X)
    ((D.harrisRationalLieDeterminantCondition_complex_iff C u X.actionObj.abelianScheme
      X.actionObj.action).mp hX) η

omit [IsCMField F] [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
/-- Two polarized complex actions with Weil frames and rational regular
frames giving the same frame unit have normalized period forms which are
rational multiples of each other. -/
theorem exists_rat_normalizedForm_of_frameUnit (X Y : PObj) (ηX : WFrame X) (ηY : WFrame Y)
    (fX : letI := auxiliaryStarRing D C; u.RegularPeriodFrame X.actionObj.action)
    (fY : letI := auxiliaryStarRing D C; u.RegularPeriodFrame Y.actionObj.action)
    (hU : letI := auxiliaryStarRing D C
      u.periodFrameUnit Y.actionObj.action h fY ηY.1 =
        u.periodFrameUnit X.actionObj.action h fX ηX.1) :
    letI := auxiliaryStarRing D C
    ∃ r : ℚ, ∀ a a' : A,
      u.normalizedRegularForm Y.actionObj.action fY (riemann Y) a a' =
        r * u.normalizedRegularForm X.actionObj.action fX (riemann X) a a' := by
  let := auxiliaryStarRing D C
  obtain ⟨cX, hcX⟩ := u.periodFrameUnit_normalizedForm preservation composition unitCoherence
    associativity comparison symmetry stability compatibility X.hasDual X.geometry
    X.inversePoincare X.evaluation X.actionObj.action h (polarizationSign hpol)
    (polarizationSign_cases hpol) X.polarization fX (riemann X)
    (polarizationRiemannForm_spec D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality u hpol X) ψ ηX
  obtain ⟨cY, hcY⟩ := u.periodFrameUnit_normalizedForm preservation composition unitCoherence
    associativity comparison symmetry stability compatibility Y.hasDual Y.geometry
    Y.inversePoincare Y.evaluation Y.actionObj.action h (polarizationSign hpol)
    (polarizationSign_cases hpol) Y.polarization fY (riemann Y)
    (polarizationRiemannForm_spec D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality u hpol Y) ψ ηY
  rw [hU] at hcY
  exact exists_rat_of_frameForms D C _ _ (u.periodFrameUnit X.actionObj.action h fX ηX.1) 1
    cX cY hcX (fun z z' => by simpa only [map_one, Units.val_one, one_mul] using hcY z z')

omit [IsCMField F] in
/-- **Variation of the period with the rational frame.** Let `X` and `Y` be
polarized complex actions with Weil frames, with rational regular frames
`fX` and `fY` giving the same frame unit, let `Y` satisfy the normalized Lie
determinant condition `hY`, and let `x` be a regular period of `fX`. If the
normalized form of `X` is positive at one real vector against
the conjugated complex structure of `fY`, then the period class of `Y` is the
class of a regular period `y` with the finite frame of `x`, the conjugated
complex structure of `fY`, and a twist whose form is a positive rational
multiple of the twist form of `x`. -/
theorem framePeriodClass_variation (K : Subgroup Gf) (X Y : PObj) (hY : Good Y)
    (ηX : WFrame X) (ηY : WFrame Y)
    (fX : letI := auxiliaryStarRing D C; u.RegularPeriodFrame X.actionObj.action)
    (fY : letI := auxiliaryStarRing D C; u.RegularPeriodFrame Y.actionObj.action)
    (hU : letI := auxiliaryStarRing D C
      u.periodFrameUnit Y.actionObj.action h fY ηY.1 =
        u.periodFrameUnit X.actionObj.action h fX ηX.1)
    (x : HarrisRegularPeriod D C)
    (hx : letI := auxiliaryStarRing D C
      IsWeilFramePeriod D C u X.actionObj.action h fX (riemann X) ηX.1 x)
    (v : B)
    (hv : letI := auxiliaryStarRing D C
      0 < (u.normalizedRegularForm X.actionObj.action fX (riemann X)).baseChange ℝ v
        (v * conjugateHom (u.realRegularPeriodHom Y.actionObj.action fY) Complex.I)) :
    letI := auxiliaryStarRing D C
    ∃ y : HarrisRegularPeriod D C,
      framePeriodClass D C preservation composition unitCoherence associativity comparison
          symmetry stability square universality compatibility h u hpol hreal K Y hY ηY =
        HarrisRegularPeriod.classOf D C K y ∧
      y.frame = x.frame ∧
      y.hodge.hom = conjugateHom (u.realRegularPeriodHom Y.actionObj.action fY) ∧
      ∃ r : ℚ, 0 < r ∧ ∀ a a' : A,
        regularFormTwist ψ y.form.unit a a' = r * regularFormTwist ψ x.form.unit a a' := by
  let := auxiliaryStarRing D C
  obtain ⟨y, hy⟩ := exists_regularFramePeriod D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality compatibility h u hpol
    hreal Y hY ηY fY
  obtain ⟨r, hr⟩ := exists_rat_normalizedForm_of_frameUnit D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h u hpol X Y ηX ηY fX fY hU
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp only [zero_mul, map_zero, lt_self_iff_false] at hv
  have hpos : 0 < r := rat_pos_of_positive (A := A)
    (u.normalizedRegularForm X.actionObj.action fX (riemann X))
    (u.normalizedRegularForm Y.actionObj.action fY (riemann Y)) r hr
    (conjugateHom (u.realRegularPeriodHom Y.actionObj.action fY) Complex.I) v hv
    (u.normalizedRegularForm_positive Y.actionObj.action fY (riemann Y) v hv0)
  refine ⟨y, framePeriodClass_eq_classOf D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality compatibility h u hpol
    hreal K Y hY ηY fY y hy, hy.2.2.trans (hU.trans hx.2.2.symm), hy.2.1, r, hpos,
    fun a a' => ?_⟩
  rw [← hy.1, ← hx.1]
  exact hr a a'

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
