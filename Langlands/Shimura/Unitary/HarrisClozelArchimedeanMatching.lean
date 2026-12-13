import Langlands.Shimura.Unitary.HarrisClozelArchimedeanFactors
import Langlands.Shimura.Unitary.HarrisUnitaryArchimedeanTopology
import Langlands.Shimura.Unitary.HarrisClozelTraceFamily

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2400000

open MeasureTheory NumberField
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CompactlySupported TensorProduct

namespace Langlands.Shimura.HarrisClozel
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.JacquetLanglands
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.ClozelRealPlace
open Langlands.Analysis.OperatorIdeals
open scoped CategoryTheory.MonObj

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] [Algebra ℚ (Adeles E)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {m : ℕ} (s : Fin m ≃ (E →+* ℝ))

open Langlands.Global.AdelicFunctoriality HarrisClozelArchimedeanTests
open scoped Classical PlaceFactor
attribute [local instance] complexGroup_borelSpace subgroupBorelSpace' subgroupSecondCountable'
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] complexGroup_locallyCompactSpace complexGroup_secondCountableTopology

local notation "GQ" => divisionRationalGroup D
local notation "G₀" => D.rationalUnitaryGroupScheme
set_option hygiene false in
local notation "Gℝ" => (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).unitary
set_option hygiene false in
local notation "Jdef" => {i : E →+* ℝ // i ≠ C.distinguished}
set_option hygiene false in
local notation "Kc" => harrisFactorComplement n (I := E →+* ℝ) C.distinguished

/-- The factor chart on the fixed subgroup has the same matrices as the
archimedean chart of the unitary group. -/
theorem realFactorsUnitaryEquiv_val (u : PlaceGroupPoints ℚ G₀ (.inl Rat.infinitePlace))
    (i : Fin m) :
    (realFactorsUnitaryEquiv D C s u i : ComplexGroup n).val () =
      (D.unitaryArchimedeanChartContinuousEquiv C u :
        ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)ˣ).val (s i) := by
  rw [realFactorsUnitaryEquiv_apply, realFactorsFinEquiv_apply, realFactorsEquiv_val,
    realFactorsAlgEquiv_apply, affinePointsEquiv_unitaryDivisionInclusion]
  rfl

private local instance : Fintype (E →+* ℝ) := Fintype.ofFinite _

variable (μG : (E →+* ℝ) → Measure (ComplexGroup n))
  (μU : Measure (noncompactInvolution n).unitary)
  (ν : Jdef → Measure (compactInvolution n).unitary)

/-- Measures of the individual real unitary factors, in the order of `s`. -/
def realUnitaryMeasures (i : Fin m) : Measure (realFactorInvolution D C (s i)).unitary :=
  factorMeasure (realFactorInvolution D C) (realFactorInvolution_distinguished D C)
    (fun j => realFactorInvolution_of_ne D C j.property) μU ν (s i)

/-- The product measure on the rational real division group. -/
def realDivisionMeasure : Measure (PlaceGroupPoints ℚ GQ (.inl Rat.infinitePlace)) :=
  Measure.map (realFactorsFinEquiv D C s).symm (Measure.pi fun i => μG (s i))

/-- The product measure on the rational real unitary group. -/
def realUnitaryMeasure : Measure (PlaceGroupPoints ℚ G₀ (.inl Rat.infinitePlace)) :=
  Measure.map (realFactorsUnitaryEquiv D C s).symm (Measure.pi (realUnitaryMeasures D C s μU ν))

variable [∀ τ, (μG τ).IsHaarMeasure] [∀ τ, (μG τ).IsMulRightInvariant]
  [μU.IsHaarMeasure] [μU.IsMulRightInvariant]
  [∀ i, (ν i).IsHaarMeasure] [∀ i, (ν i).IsMulRightInvariant]

theorem realUnitaryMeasures_haar (i : Fin m) :
    (realUnitaryMeasures D C s μU ν i).IsHaarMeasure ∧
    (realUnitaryMeasures D C s μU ν i).IsMulRightInvariant :=
  factorMeasure_haar _ _ _ _ _ _

omit [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] [Algebra ℚ (Adeles E)]
  [Algebra.IsCentral F A] [∀ τ, (μG τ).IsMulRightInvariant] in
theorem realDivisionMeasure_haar : (realDivisionMeasure D C s μG).IsHaarMeasure := by
  let _ : (Measure.pi (fun i => μG (s i))).IsHaarMeasure := Measure.pi.isHaarMeasure _
  exact (realFactorsFinEquiv D C s).symm.isHaarMeasure_map (Measure.pi fun i => μG (s i))

theorem realUnitaryMeasure_haar : (realUnitaryMeasure D C s μU ν).IsHaarMeasure := by
  let _ : ∀ i, (realUnitaryMeasures D C s μU ν i).IsHaarMeasure :=
    fun i => (realUnitaryMeasures_haar D C s μU ν i).1
  let e := realFactorsUnitaryEquiv D C s
  have _ : ∀ i, SigmaCompactSpace (realFactorInvolution D C (s i)).unitary := by
    intro i
    have hp : Function.Surjective (fun x => e x i) := by
      intro y
      refine ⟨e.symm (Function.update 1 i y), ?_⟩
      simp only [e.apply_symm_apply, Function.update_self]
    rw [← isSigmaCompact_univ_iff, ← Set.range_eq_univ.mpr hp]
    exact isSigmaCompact_range ((continuous_apply i).comp e.continuous)
  let _ : (Measure.pi (realUnitaryMeasures D C s μU ν)).IsHaarMeasure := Measure.pi.isHaarMeasure _
  exact (realFactorsUnitaryEquiv D C s).symm.isHaarMeasure_map
    (Measure.pi (realUnitaryMeasures D C s μU ν))

variable {μG μU ν}
  {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {ξK : Representation ℂ Gℝ W}
  {ξ : HarrisUnitaryLieAlgebra n (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ W}
  {κ : (E →+* ℝ) → Fin n → ℤ} {hξ : IsHarrisUnitaryDifferential ξK ξ}
  [MeasurableSpace Kc] [BorelSpace Kc]
  (tests : HarrisClozelArchimedeanTests κ hξ μG μU ν)

/-- Matching at rational infinity for the cohomological unitary test. -/
theorem isMatchingAt_archimedeanTests :
    IsMatchingAt D (.inl Rat.infinitePlace) (realDivisionMeasure D C s μG)
      (realUnitaryMeasure D C s μU ν)
      (fun y => ∏ i, tests.twistedTest (s i) (realFactorsFinEquiv D C s y i))
      (fun u => tests.unitaryTest (D.unitaryArchimedeanChartContinuousEquiv C u)) := by
  let _ : ∀ i, (realUnitaryMeasures D C s μU ν i).IsHaarMeasure :=
    fun i => (realUnitaryMeasures_haar D C s μU ν i).1
  let _ : ∀ i, (realUnitaryMeasures D C s μU ν i).IsMulRightInvariant :=
    fun i => (realUnitaryMeasures_haar D C s μU ν i).2
  let σ := realFactorInvolution D C
  have hd := realFactorInvolution_distinguished D C
  have hc : ∀ i : Jdef, σ i = compactInvolution n := fun i => realFactorInvolution_of_ne D C i.property
  let f := tests.unitaryFactor σ hd hc
  have hf (u : PlaceGroupPoints ℚ G₀ (.inl Rat.infinitePlace)) :
      tests.unitaryTest (D.unitaryArchimedeanChartContinuousEquiv C u) =
      ∏ i, f (s i) (realFactorsUnitaryEquiv D C s u i) := by
    let x := realFactorsUnitaryEquiv D C s u
    let z : ∀ τ, (σ τ).unitary := fun τ => s.apply_symm_apply τ ▸ x (s.symm τ)
    have hz (i : Fin m) : z (s i) = x i := by
      unfold z
      apply eq_of_heq
      rw [eqRec_heq_iff, s.symm_apply_apply]
    rw [tests.unitaryTest_eq_prod σ hd hc _ z, ← Equiv.prod_comp s]
    · exact Finset.prod_congr rfl fun i _ => congrArg (f (s i)) (hz i)
    · intro τ
      obtain ⟨i, rfl⟩ := s.surjective τ
      rw [hz]
      exact realFactorsUnitaryEquiv_val D C s u i
  rw [funext hf]
  exact isMatchingAt_real D C s (fun i => μG (s i)) (realUnitaryMeasures D C s μU ν)
    (fun i => tests.twistedTest (s i)) (fun i => f (s i))
    (fun i => tests.associated_factor σ hd hc (s i))

end Langlands.Shimura.HarrisClozel
