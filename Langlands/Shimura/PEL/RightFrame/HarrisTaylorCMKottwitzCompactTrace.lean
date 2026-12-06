import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzConvolutionDescent
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzQuotientExpansion
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzCompactTest
import Langlands.Analysis.Local.CompactQuotientConvolutionTraceClassProof
import Langlands.Analysis.Local.QuotientMeasureExistence

/-! # The trace-class Harris quotient test and its geometric expansion -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NumberField Set Topology MeasureTheory
open scoped Classical CompactlySupported
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.QuotientIntegration
open Langlands.TraceFormula

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

namespace Langlands.Shimura.KottwitzGlobal

open KottwitzReal Langlands.Analysis.DixmierMalliavin

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
    (σ : AlgebraInvolution ℚ A)

local notation "H" => QuotientPoints σ
local notation "Λ" => rationalSubgroup σ
set_option hygiene false in
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints σ

variable (χ : Subgroup.center (σ.Points ℝ) →* ℂˣ)
    {R : Type*} [CommRing R] (ι : R →+* ℂ) (J : OpenSubgroup Gf)

/-- The scale-corrected finite test is invariant on the right under its defining level. -/
theorem compactFiniteTest_rightInvariant (hJc : IsCompact (J.toSubgroup : Set Gf))
    (w : Gf ⧸ J.toSubgroup →₀ R) (l : Gf) (hl : l ∈ J) (g : Gf) :
    compactFiniteTest σ χ J.toSubgroup ι J.isOpen hJc w (g * l) =
      compactFiniteTest σ χ J.toSubgroup ι J.isOpen hJc w g := by
  simp only [compactFiniteTest, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk,
    Finset.sum_apply, Pi.mul_apply, cosetIndicator_mul J.toSubgroup _ _ hl]

/-- A finite intersection of conjugates of the defining level gives a common left open level. -/
theorem compactFiniteTest_exists_leftInvariant (hJc : IsCompact (J.toSubgroup : Set Gf))
    (w : Gf ⧸ J.toSubgroup →₀ R) :
    ∃ L : OpenSubgroup Gf, ∀ l ∈ L, ∀ g,
      compactFiniteTest σ χ J.toSubgroup ι J.isOpen hJc w (l * g) =
        compactFiniteTest σ χ J.toSubgroup ι J.isOpen hJc w g := by
  let V (q : w.support) : OpenSubgroup Gf :=
    J.comap (MulAut.conj (q.val.out⁻¹)).toMonoidHom (by
      have hconj : (⇑(MulAut.conj (q.val.out⁻¹)).toMonoidHom) =
          fun x : Gf => q.val.out⁻¹ * x * q.val.out := by
        funext x
        change (MulAut.conj (q.val.out⁻¹)) x = _
        simp only [MulAut.conj_apply, inv_inv]
      rw [hconj]
      exact (continuous_const.mul continuous_id).mul continuous_const)
  let L := OpenSubgroup.iInfOfFinite V
  refine ⟨L, ?_⟩
  intro l hl g
  simp only [compactFiniteTest, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk,
    Finset.sum_apply, Pi.mul_apply]
  apply Finset.sum_congr rfl
  intro q hq
  have hlq : l ∈ V ⟨q, hq⟩ := OpenSubgroup.iInfOfFinite_le V ⟨q, hq⟩ hl
  have hmem : q.out⁻¹ * l * q.out ∈ J.toSubgroup := by
    change (MulAut.conj q.out⁻¹) l ∈ J.toSubgroup at hlq
    simpa only [MulAut.conj_apply, inv_inv] using hlq
  rw [cosetIndicator_mul_left J.toSubgroup q.out g hmem]

variable [T2Space (QuotientPoints σ)] [LocallyCompactSpace (QuotientPoints σ)]
    [SecondCountableTopology (QuotientPoints σ)] [DiscreteTopology (rationalSubgroup σ)]
    (μ : Measure (QuotientPoints σ)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

private theorem exists_rationalQuotientMeasure :
    ∃ ν : Measure (LeftQuotient Λ), IsCompatible Λ μ Measure.count ν := by
  let : (Measure.count : Measure Λ).IsHaarMeasure :=
    { lt_top_of_isCompact := fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete
      toIsMulLeftInvariant := inferInstance
      open_pos := fun _ _ hU => Measure.count_ne_zero hU }
  exact compatibleMeasureExists Λ Subgroup.isClosed_of_discreteTopology μ Measure.count

/-- A measure on the rational left quotient compatible with the supplied ambient Haar measure
and counting measure on the rational subgroup. -/
def rationalQuotientMeasure : Measure (LeftQuotient Λ) :=
  (exists_rationalQuotientMeasure σ μ).choose

theorem rationalQuotientMeasure_isCompatible :
    IsCompatible Λ μ Measure.count (rationalQuotientMeasure σ μ) :=
  (exists_rationalQuotientMeasure σ μ).choose_spec

end Langlands.Shimura.KottwitzGlobal

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution KottwitzReal KottwitzGlobal Langlands.GroupScheme Langlands.Global

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

set_option hygiene false in
local notation "σ" => D.rationalInvolution
set_option hygiene false in
local notation "H" => QuotientPoints D.rationalInvolution
set_option hygiene false in
local notation "Λ" => rationalSubgroup D.rationalInvolution
set_option hygiene false in
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints

variable [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [DiscreteTopology Λ] [CompactSpace (LeftQuotient Λ)]
    (μ : Measure H) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (ν : Measure (LeftQuotient Λ)) (hν : IsCompatible Λ μ Measure.count ν)

omit [μ.IsMulRightInvariant] in
set_option maxHeartbeats 850000 in
/-- The integrated action of the restricted real test times the scale-corrected finite test is
trace class on the compact rational quotient. -/
theorem isTraceClass_compactQuotientTest
    (hG : IsConnectedReductive D.rationalGroupScheme)
    {χ : Subgroup.center ((σ).Points ℝ) →* ℂˣ} (f : TestFunction σ χ)
    {R : Type*} [CommRing R] (ι : R →+* ℂ) (J : OpenSubgroup Gf)
    (hJc : IsCompact (J : Set Gf)) (w : Gf ⧸ J.toSubgroup →₀ R) :
    IsTraceClass (quotientIntegratedAction σ μ ν hν
      (compactQuotientTest σ χ J.toSubgroup ι J.isOpen hJc f w)) := by
  let : T2Space (LeftQuotient Λ) :=
    leftQuotient_t2Space Λ Subgroup.isClosed_of_discreteTopology
  let : ν.Regular := hν.regular
  let : IsFiniteMeasureOnCompacts (Measure.count : Measure Λ) :=
    ⟨fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete⟩
  let π := quotientRightRegular Λ ν hν.right_invariant
  let hπnorm := norm_quotientRightRegular_apply Λ ν hν.right_invariant
  let hπmeas := aestronglyMeasurable_quotientRightRegular_apply Λ ν hν.right_invariant μ
  let hπ := quotientRightRegular_coeFn Λ ν hν.right_invariant
  obtain ⟨L, hL⟩ := compactFiniteTest_exists_leftInvariant σ χ ι J hJc w
  let v := compactFiniteTest σ χ J.toSubgroup ι J.isOpen hJc w
  obtain ⟨m, Φ, Ψ, hsum⟩ := D.exists_kottwitzQuotient_sum_convolution hG μ f v L J hL
    (compactFiniteTest_rightInvariant σ χ ι J hJc w)
  let F := compactQuotientTest σ χ J.toSubgroup ι J.isOpen hJc f w
  let a (i : Fin m) (x : H) := ∫ y, Φ i y * Ψ i (y⁻¹ * x) ∂μ
  have he : (F : H → ℂ) = ∑ i, a i := by
    funext x
    change f.toFun x.1.val * v x.2 = _
    simpa only [Finset.sum_apply, a] using hsum x
  obtain ⟨hI, hT⟩ := exists_isTraceClass_integratedIsometricAction_finsetSum
    μ π hπnorm hπmeas Finset.univ a (fun i _ =>
      compactQuotientConvolutionTraceClass Λ Subgroup.isClosed_of_discreteTopology
        Measure.count μ ν hν inferInstance π hπnorm hπmeas hπ (Φ i) (Ψ i))
  change IsTraceClass (integratedIsometricAction μ π hπnorm hπmeas F
    (F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport))
  rwa [integratedIsometricAction_congr μ π hπnorm hπmeas he _ hI]

/-- The trace of the compact quotient test equals the geometric sum with the specified measures. -/
theorem geometricValue_eq_compactQuotientTrace
    (hG : IsConnectedReductive D.rationalGroupScheme)
    {χ : Subgroup.center ((σ).Points ℝ) →* ℂˣ} (f : TestFunction σ χ)
    {R : Type*} [CommRing R] (ι : R →+* ℂ) (J : OpenSubgroup Gf)
    (hJc : IsCompact (J : Set Gf)) (w : Gf ⧸ J.toSubgroup →₀ R)
    (S : GeometricSide σ μ f.toFun (fun y => ι (w y))) :
    S.value = operatorTrace (quotientIntegratedAction σ μ ν hν
      (compactQuotientTest σ χ J.toSubgroup ι J.isOpen hJc f w)) := by
  exact GeometricSide.value_eq_quotientTrace σ μ ν hν S _
    (compactQuotientTest_eq_orbitTest σ χ J.toSubgroup ι J.isOpen hJc f w)
    (D.isTraceClass_compactQuotientTest μ ν hν hG f ι J hJc w)

end Langlands.Shimura.CentralSimpleUnitaryData
