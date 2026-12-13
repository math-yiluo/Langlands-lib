import Langlands.Shimura.Unitary.HarrisClozelUnitaryNormRealPlace
import Langlands.Shimura.Unitary.HarrisClozelDivisionFibreVanishing
import Langlands.Shimura.Unitary.HarrisClozelFibreClosedOrbits
import Langlands.Shimura.Unitary.HarrisClozelPlaceRepresentatives

/-! # Sign invariance from a single signature factor -/
noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false

open MeasureTheory NumberField
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.ClozelRealPlace
open scoped CompactlySupported CategoryTheory.MonObj TensorProduct

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace complexGroup_borelSpace

namespace Langlands.Shimura.HarrisClozel

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "AG" => AdelicGroupPoints F Gd
local notation "Nd" => normOneSubgroup F Gd
local notation "s" => D.involution.baseChange (Adeles E)
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)

variable {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  (τ : E →+* ℝ) (S : Finset (Place F))
  (fLocal : (j : Place F) → PlaceGroupPoints F (divisionGroup (E := F) (A := A)) j → ℂ)
  (μG : Measure (ComplexGroup n)) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]

local notation "vτ" => NumberField.InfinitePlace.mk (Φ τ)

/-- The factorization includes the place of `τ` and its test has the elliptic
orbital integral identities in signature coordinates. -/
def HasEllipticSignatureFactor : Prop :=
  (.inl vτ : Place F) ∈ S ∧
  HasEllipticTwistedOrbitalIntegrals (realFactorInvolution D C τ) μG
    (fLocal (.inl vτ) ∘ (signaturePlaceChart D C τ).symm)

variable (δ : Aˣ) [hreg : Fact (JacquetLanglands.IsRegular F A (D.involution.twistedNorm δ))]

/-- Nonellipticity in a signature chart with the elliptic identities forces local
vanishing along the entire regular norm fibre. -/
theorem hasVanishingRealFactor_of_not_elliptic
    (hep : HasEllipticSignatureFactor D C τ S fLocal μG)
    (hne : ¬ IsElliptic (realFactorPoint D C (D.involution.twistedNorm δ) τ))
    (x : AG) (hx : (s).twistedNorm (coord x) = (s).twistedNorm (baseChangeUnit (Adeles E) δ)) :
    HasVanishingRealFactor D S fLocal x := by
  let _ : IsCMField F := IsCMField.ofCMExtension E F
  let _ : FiniteDimensional E A := Module.Finite.trans F A
  have he := isRealFactorChart_signaturePlaceChart D C τ
  have hN := twistedNorm_realFactorChart_of_fibre D C he δ x hx
  have hr := hN.symm ▸ isRegular_realFactorPoint D C hreg.out τ
  refine ⟨vτ, signaturePlaceChart D C τ, realFactorInvolution D C τ, μG, inferInstance,
    hep.1, he.1, ?_, ?_⟩
  · exact complexPlaceTwistedData_of_regular _ _
      (preservesRealMatrixTrace_of_signature _ (realFactorInvolution_apply D C τ)) hr μG
  · exact (hep.2 _ hr).1 (by rwa [hN])

/-- A single signature test satisfying the elliptic identities suffices for sign
invariance on every regular unitary norm fibre under the rank or compact-place hypothesis. -/
theorem hasRealSignInvariantFibreIntegrals_of_signature
    (hn : 3 ≤ n ∨ ∃ ρ, ρ ≠ C.distinguished)
    (ha : D.involution.twistedNorm δ ∈ D.involution.unitary)
    (hep : HasEllipticSignatureFactor D C τ S fLocal μG)
    (hG : IsConnectedReductive Gd)
    (U : (j : Place F) → Subgroup (PlaceGroupPoints F Gd j))
    (φ : C_c(AG, ℂ)) (hf : IsAdelicFactorization F S fLocal U φ)
    (μF : Measure (divisionNormOneFibreCentralizer D δ)) [μF.IsHaarMeasure] [μF.Regular]
    [μF.IsMulRightInvariant] (νF : Measure (LeftQuotient (divisionNormOneFibreCentralizer D δ)))
    (hνF : IsCompatible (divisionNormOneFibreCentralizer D δ) (Measure.haar : Measure Nd) μF νF) :
    HasRealSignInvariantFibreIntegrals D δ νF (canonicalNormOneTest F Gd hG φ) := by
  by_cases hell : IsElliptic (realFactorPoint D C (D.involution.twistedNorm δ) τ)
  · exact hasRealSignInvariantFibreIntegrals_of_algebraChart D δ μF νF hνF hG S fLocal U φ hf μG
      (hasAlgebraChartTwistedData_of_unitCircleRoot D C δ τ S fLocal μG hep.1 hep.2
        (hasUnitCircleRoot_of_elliptic (Nat.zero_lt_of_lt C.rank_gt_one) hell))
  have hz (x : Nd) (hx : (s).twistedNorm (coord x.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ)) :
      divisionNormOneFibreOrbitalIntegral D δ νF (canonicalNormOneTest F Gd hG φ) x hx = 0 := by
    let _ : FiniteDimensional E A := Module.Finite.trans F A
    have hc := isClosed_divisionTwistedOrbit_of_fibre D hG δ ha hreg.out
      (nonempty_placeFibreRepresentatives D C δ) x hx
    exact divisionNormOneFibreOrbitalIntegral_eq_zero_of_vanishingRealFactor D S fLocal U φ hf
      δ hG μF νF hνF x hc hx (hasVanishingRealFactor_of_not_elliptic D C τ S fLocal μG δ hep hell x.val hx)
  obtain ⟨w, hw⟩ := exists_regularNormFixedField_realPlace_of_unitary D C δ hn ha
  refine ⟨w, hw, fun x hx => ?_⟩
  exact (hz _ _).trans (hz x hx).symm

end Langlands.Shimura.HarrisClozel
