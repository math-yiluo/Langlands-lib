import Langlands.Shimura.Unitary.HarrisClozelGeometricComparison

/-! # Vanishing of sign-invariant division fibre weights -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

open MeasureTheory NumberField
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.JacquetLanglands
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.ClozelRealPlace
open scoped CategoryTheory.MonObj CompactlySupported TensorProduct

namespace Langlands.Shimura.HarrisClozel

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "AG" => AdelicGroupPoints F Gd
local notation "Nd" => normOneSubgroup F Gd
local notation "Γ" => rationalNormOneSubgroup F Gd
local notation "θN" =>
  MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv (divisionNormOneInvolution D))
local notation "s" => D.involution.baseChange (Adeles E)
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)

variable (δ : Aˣ) [hreg : Fact (IsRegular F A (D.involution.twistedNorm δ))]

local notation "C" => D.involution.normCentralizer δ
local notation "C₀" => regularNormFixedField D.toSecondKindInvolution δ
local notation "a" => D.involution.twistedNorm δ
local notation "aE" => (s).twistedNorm (baseChangeUnit (Adeles E) δ)

private local instance : Field C :=
  regularNormCentralizerField D.toSecondKindInvolution δ hreg.out
private local instance : FiniteDimensional E C :=
  regularNormCentralizer_finite D.toSecondKindInvolution δ
private local instance : Algebra.IsQuadraticExtension C₀ C :=
  regularNorm_isQuadraticExtension D.toSecondKindInvolution δ
private local instance : FiniteDimensional C₀ C :=
  .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)
private local instance : NumberField C := NumberField.of_module_finite E _
private local instance : NumberField C₀ := NumberField.of_module_finite E _

/-- At some real place of the fixed field, sign translation preserves the twisted
orbital integral at every point of the regular norm fibre. -/
def HasRealSignInvariantFibreIntegrals
    (ν : Measure (LeftQuotient (divisionNormOneFibreCentralizer D δ))) (f : Nd → ℂ) : Prop :=
  ∃ w : NumberField.InfinitePlace C₀, w.IsReal ∧
    ∀ (x : Nd) (hx : (s).twistedNorm (coord x.val) = aE),
      divisionNormOneFibreOrbitalIntegral D δ ν f (divisionRegularNormSignUnit D δ w * x)
          (divisionRegularNormSignUnit_mul_twistedNorm D δ w x hx) =
        divisionNormOneFibreOrbitalIntegral D δ ν f x hx

variable [(Measure.haar : Measure (normOneSubgroup F
    (divisionGroup (E := F) (A := A)))).IsMulLeftInvariant]
  (μC : Measure (divisionNormOneFibreCentralizer D δ)) [μC.IsHaarMeasure] [μC.Regular]
  [μC.IsMulRightInvariant]
  (ν : Measure (LeftQuotient (divisionNormOneFibreCentralizer D δ)))
  (hν : IsCompatible (divisionNormOneFibreCentralizer D δ)
    (Measure.haar : Measure (normOneSubgroup F (divisionGroup (E := F) (A := A)))) μC ν)
  (hG : IsConnectedReductive (divisionGroup (E := F) (A := A)))

include μC hν in
/-- The chart data for the archimedean component give sign invariance of the
canonical norm-one test on the whole fibre. -/
theorem hasRealSignInvariantFibreIntegrals_of_algebraChart
    (S : Finset (Place F)) (fLocal : (v : Place F) → PlaceGroupPoints F Gd v → ℂ)
    (U : (v : Place F) → Subgroup (PlaceGroupPoints F Gd v))
    (f : C_c(AG, ℂ)) (hf : IsAdelicFactorization F S fLocal U f)
    (μreal : Measure (ComplexGroup n)) [μreal.IsHaarMeasure]
    (hchart : HasAlgebraChartTwistedData D S fLocal μreal δ) :
    HasRealSignInvariantFibreIntegrals D δ ν (canonicalNormOneTest F Gd hG f) := by
  obtain ⟨w, v, e, τ, hw, he, halg, hv, hS, hφ, hdata⟩ := hchart
  have hdiv : D.IsDivision := fun _ hx => isUnit_iff_ne_zero.mpr hx
  refine ⟨w, hw, divisionNormOneFibreOrbitalIntegral_signUnit_mul_of_rational D δ
    Measure.haar μC ν hν _ hdiv hG w hw fun x hxr hx => ?_⟩
  have hr := hdata _ (isRegular_twistedNorm_chart_of_mem_fibre D he halg δ hreg.out x hxr hx)
  exact divisionNormOneFibreOrbitalIntegral_signUnit_mul_canonical D δ w v e τ
    hdiv hG he hv S hS fLocal U f hf μreal hφ μC ν hν x hx
    (divisionFibreSignData_of_rational D δ w he hdiv hG hv μreal f μC x hxr hx hr.1 hr.2)

include μC hν hG in
/-- If the fibre integrals are invariant under a real sign translation and the regular
fibre has no contributing principal point, all its class weights vanish. -/
theorem divisionNormOneFibreClassWeight_eq_zero_of_no_contributingPrincipal (f : Nd → ℂ)
    (hsign : HasRealSignInvariantFibreIntegrals D δ ν f)
    (h : ∀ z : Γ, (s).twistedNorm (coord (z : Nd).val) = aE →
      ¬ ∃ x : Nd, f (twistedConj θN x (z : Nd)) ≠ 0)
    (q : QuadraticIdeleNormClass C₀ C) :
    divisionNormOneFibreClassWeight D δ ν f q = 0 := by
  let : Algebra F C := inferInstanceAs (Algebra F (Subalgebra.centralizer F {(a).val}))
  let : IsTotallyComplex C := isTotallyComplex_of_algebra F C
  have hdiv : D.IsDivision := fun _ hx => isUnit_iff_ne_zero.mpr hx
  have hprincipal (c : QuadraticIdeleNormClass C₀ C)
      (hc : HasPrincipalNormClassRepresentative C₀ C c) :
      divisionNormOneFibreClassWeight D δ ν f c = 0 := by
    obtain ⟨k, rfl⟩ := hc
    obtain ⟨z, hz, hzc⟩ := exists_rationalNormOne_fibreClass_eq_principal D δ k
    rw [← hzc, divisionNormOneFibreClassWeight_class D δ Measure.haar μC ν hν f hdiv hG _ hz,
      divisionNormOneFibreOrbitalIntegral]
    by_contra hn
    exact h ⟨rationalNormOne F Gd z, ⟨z, rfl⟩⟩ hz
      (exists_ne_zero_of_twistedOrbitalIntegral_ne_zero _ _ _ _ hn)
  by_cases hq : HasPrincipalNormClassRepresentative C₀ C q
  · exact hprincipal q hq
  · obtain ⟨w, hw, hinv⟩ := hsign
    have hv : (chosenInfinitePlaceAbove (L := C) w).IsRamified C₀ := by
      rw [NumberField.InfinitePlace.isRamified_iff, chosenInfinitePlaceAbove_comap]
      exact ⟨IsTotallyComplex.isComplex _, hw⟩
    have hq' := hasPrincipalNormClassRepresentative_realSign_mul w hv q hq
    rw [← divisionNormOneFibreClassWeight_sign_mul D δ Measure.haar μC ν hν f hdiv hG w hinv]
    exact hprincipal _ hq'

include μC hν hG in
/-- The total weight of a real-sign-invariant fibre without contributing principal
points is zero. -/
theorem divisionFibreTotalWeight_eq_zero_of_no_contributingPrincipal (f : Nd → ℂ)
    (hsign : HasRealSignInvariantFibreIntegrals D δ ν f)
    (h : ∀ z : Γ, (s).twistedNorm (coord (z : Nd).val) = aE →
      ¬ ∃ x : Nd, f (twistedConj θN x (z : Nd)) ≠ 0) :
    divisionFibreTotalWeight D δ ν f = 0 := by
  simp [divisionFibreTotalWeight,
    divisionNormOneFibreClassWeight_eq_zero_of_no_contributingPrincipal D δ μC ν hν hG f hsign h]

end Langlands.Shimura.HarrisClozel
