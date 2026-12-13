import Langlands.Shimura.Unitary.HarrisClozelRealNormObstruction
import Langlands.Shimura.Unitary.HarrisClozelRegularTwistedDensity
import Langlands.Shimura.Unitary.HarrisClozelObstructedOrbit
import Langlands.Shimura.Unitary.HarrisClozelRegularFibreExpansion

/-! # Associated tests and real obstructions on adelic norm fibres -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedSectionVars false

open NumberField Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.JacquetLanglands
open scoped TensorProduct CategoryTheory.MonObj Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Shimura.HarrisClozel

open AlgebraInvolution FiniteUnitary
open MeasureTheory Langlands.Global.AdelicGroupPoints Langlands.Shimura.ClozelRealPlace
open Langlands.BaseChange Langlands.GroupScheme Langlands.ClassFieldTheory.Global

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace complexGroup_borelSpace

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A] [FiniteDimensional E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "AG" => AdelicGroupPoints F Gd
local notation "s" => D.involution.baseChange (Adeles E)
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)

/-- The division chart at `v` intertwines the twists and agrees with the signature
chart at `τ` on all rational points. -/
def IsRealFactorChart (τ : E →+* ℝ) (v : NumberField.InfinitePlace F)
    (e : PlaceGroupPoints F Gd (.inl v) ≃ₜ* ComplexGroup n) : Prop :=
  IsDivisionPlaceChart D v e (realFactorInvolution D C τ) ∧
  ∀ q : RationalGroupPoints F Gd, e (atPlace F Gd (.inl v) (rational F Gd q)) =
    realFactorPoint D C (divisionRationalUnitsEquiv A q) τ

variable {τ : E →+* ℝ} {v : NumberField.InfinitePlace F}
  {e : PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inl v) ≃ₜ* ComplexGroup n}

/-- The centre compatibility of the signature chart identifies the characteristic
polynomial of a rational point with its reduced characteristic polynomial over `Φ τ`. -/
theorem isAlgebraPlaceChart_of_realFactorChart (he : IsRealFactorChart D C τ v e) :
    IsAlgebraPlaceChart v e := by
  let _ : Algebra E ℝ := τ.toAlgebra
  let _ : Algebra F ℂ := (Φ τ).toAlgebra
  refine ⟨Φ τ, fun q => ?_⟩
  rw [he.2]
  unfold realFactorPoint matrixOf
  rw [realFactorsEquiv_point]
  exact (FiniteUnitary.reducedCharpoly_eq_of_centerCompatibleChart D.dimension
    (C.equiv τ).toAlgHom (C.equiv τ).surjective (C.center τ) (divisionRationalUnitsEquiv A q : A)).symm

/-- All points of an adelic twisted norm fibre have the same twisted norm in the chart. -/
theorem twistedNorm_realFactorChart_of_fibre (he : IsRealFactorChart D C τ v e)
    (δ : Aˣ) (x : AG) (hx : (s).twistedNorm (coord x) =
      (s).twistedNorm (baseChangeUnit (Adeles E) δ)) :
    (realFactorInvolution D C τ).twistedNorm (e (atPlace F Gd (.inl v) x)) =
      realFactorPoint D C (D.involution.twistedNorm δ) τ := by
  have h : x * divisionAdelicInvolution D x =
      rational F Gd ((divisionRationalUnitsEquiv A).symm (D.involution.twistedNorm δ)) := by
    apply (coord).injective
    rw [_root_.map_mul, divisionAdelicTensorUnitsEquiv_involution,
      divisionAdelicTensorUnitsEquiv_rational, MulEquiv.apply_symm_apply, ← twistedNorm_baseChange]
    exact hx
  rw [twistedNorm_chart_atPlace D he.1, h, he.2, MulEquiv.apply_symm_apply]

variable (S : Finset (Place F)) (fLocal : (j : Place F) → PlaceGroupPoints F (divisionGroup (E := F) (A := A)) j → ℂ)

/-- Associated test pairs in compatible charts at all real places. -/
def HasAssociatedRealFactors : Prop :=
  ∀ τ : E →+* ℝ, ∃ (v : NumberField.InfinitePlace F)
    (e : PlaceGroupPoints F Gd (.inl v) ≃ₜ* ComplexGroup n)
    (μG : Measure (ComplexGroup n)) (_ : μG.IsHaarMeasure) (_ : μG.IsMulRightInvariant)
    (ηH : Measure (realFactorInvolution D C τ).unitary) (f : (realFactorInvolution D C τ).unitary → ℂ),
    (.inl v : Place F) ∈ S ∧ IsRealFactorChart D C τ v e ∧
    ClozelRealPlace.IsAssociated (realFactorInvolution D C τ) μG ηH (fLocal (.inl v) ∘ e.symm) f

variable (δ : Aˣ) [hreg : Fact (JacquetLanglands.IsRegular F A (D.involution.twistedNorm δ))]

/-- Given associated real factors, failure of rational unitary conjugacy provides
an obstructed real factor for every point of the adelic fibre. -/
theorem hasObstructedRealFactor_of_no_unitary_conj
    (hqs : ∀ w : Langlands.Global.FinitePlace E, ¬ IsSplitPlace E F w →
      IsQuasiSplitAt D.toSecondKindInvolution n w)
    (ha : HasAssociatedRealFactors D C S fLocal)
    (hn : ∀ y : Aˣ, y⁻¹ * D.involution.twistedNorm δ * y ∉ D.involution.unitary)
    (x : AG) (hx : (s).twistedNorm (coord x) = (s).twistedNorm (baseChangeUnit (Adeles E) δ)) :
    HasObstructedRealFactor D S fLocal x := by
  obtain ⟨τ, hτ⟩ := exists_realNormObstruction_of_no_unitary_conj D C δ hqs hn
  obtain ⟨v, e, μG, hμ, hright, ηH, f, hv, he, hassoc⟩ := ha τ
  have hN := twistedNorm_realFactorChart_of_fibre D C he δ x hx
  refine ⟨v, e, realFactorInvolution D C τ, μG, hμ, ηH, f, hv, he.1, hassoc, ?_, ?_⟩
  · refine complexPlaceTwistedData_of_regular _ _
      (preservesRealMatrixTrace_of_signature _ (realFactorInvolution_apply D C τ)) ?_ μG
    rw [hN]
    exact isRegular_realFactorPoint D C hreg.out τ
  · rw [hN]
    exact hτ

private local instance associatedFactorNormCentralizerFinite (δ : Aˣ)
    [Fact (JacquetLanglands.IsRegular F A (D.involution.twistedNorm δ))] :
    FiniteDimensional E (D.involution.normCentralizer δ) :=
  regularNormCentralizer_finite D.toSecondKindInvolution δ

private local instance associatedFactorFixedFieldNumberField (δ : Aˣ)
    [Fact (JacquetLanglands.IsRegular F A (D.involution.twistedNorm δ))] :
    NumberField (regularNormFixedField D.toSecondKindInvolution δ) :=
  NumberField.of_module_finite E _

/-- A real place of the fixed field above a chart with the elliptic identities
suffices for the algebra-chart data used in the sign argument. -/
theorem hasAlgebraChartTwistedData_of_realFactorChart
    (μG : Measure (ComplexGroup n)) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
    (he : IsRealFactorChart D C τ v e) (hv : (.inl v : Place F) ∈ S)
    (hep : HasEllipticTwistedOrbitalIntegrals (realFactorInvolution D C τ) μG
      (fLocal (.inl v) ∘ e.symm))
    (w : NumberField.InfinitePlace (regularNormFixedField D.toSecondKindInvolution δ))
    (hw : w.IsReal) (hwv : v.comap (algebraMap E F) = infinitePlaceBelow (K := E) w) :
    HasAlgebraChartTwistedData D S fLocal μG δ := by
  refine ⟨w, v, e, realFactorInvolution D C τ, hw, he.1,
    isAlgebraPlaceChart_of_realFactorChart D C he, hwv, hv, hep, fun g hg => ?_⟩
  exact complexPlaceTwistedData_of_regular _ g
    (preservesRealMatrixTrace_of_signature _ (realFactorInvolution_apply D C τ)) hg μG

end Langlands.Shimura.HarrisClozel
