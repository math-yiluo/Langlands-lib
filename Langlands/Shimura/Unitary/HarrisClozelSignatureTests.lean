import Langlands.Shimura.Unitary.HarrisClozelArchimedeanMatching
import Langlands.Shimura.Unitary.HarrisClozelRegroupTests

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

open Langlands.Global.AdelicFunctoriality HarrisClozelArchimedeanTests
open scoped Classical PlaceFactor
attribute [local instance] complexGroup_borelSpace subgroupBorelSpace' subgroupSecondCountable'
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] complexGroup_locallyCompactSpace complexGroup_secondCountableTopology

local notation "GQ" => divisionRationalGroup D
set_option hygiene false in
local notation "G₀" => D.rationalUnitaryGroupScheme
set_option hygiene false in
local notation "Gℝ" => (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).unitary
set_option hygiene false in
local notation "Jdef" => {i : E →+* ℝ // i ≠ C.distinguished}
set_option hygiene false in
local notation "Kc" => harrisFactorComplement n (I := E →+* ℝ) C.distinguished

private local instance : Fintype (E →+* ℝ) := Fintype.ofFinite _

variable (μG : (E →+* ℝ) → Measure (ComplexGroup n))
  (μU : Measure (noncompactInvolution n).unitary)
  (ν : Jdef → Measure (compactInvolution n).unitary)

variable {μG μU ν}
  {W : Type} [AddCommGroup W] [Module ℂ W]
  {ξK : Representation ℂ Gℝ W}
  {ξ : HarrisUnitaryLieAlgebra n (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ W}
  {κ : (E →+* ℝ) → Fin n → ℤ} {hξ : IsHarrisUnitaryDifferential ξK ξ}
  (tests : HarrisClozelArchimedeanTests κ hξ μG μU ν)

set_option hygiene false in
local notation "Gd" => divisionGroup (E := F) (A := A)

variable (hΦ : IsCMSection E F Φ)
  (φ : ∀ w : Global.FinitePlace F, PlaceGroupPoints F Gd (.inr w) → ℂ)
  (f : ∀ q : Global.FinitePlace ℚ, PlaceGroupPoints ℚ G₀ (.inr q) → ℂ)

/-- Extend finite division tests by the twisted tests in the signature charts. -/
def signatureDivisionTests : ∀ v, PlaceGroupPoints F Gd v → ℂ
  | .inl w => Equiv.piCongrLeft (fun v => PlaceGroupPoints F Gd (.inl v) → ℂ)
      (signaturePlaces hΦ) (fun τ => tests.twistedTest τ ∘ signaturePlaceChart D C τ) w
  | .inr w => φ w

section
omit [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] [Algebra ℚ (Adeles E)]
  [IsScalarTower E F A] [Algebra.IsCentral F A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  [IsScalarTower ℚ F A]
theorem signatureDivisionTests_apply (τ : E →+* ℝ) :
    signatureDivisionTests D C tests hΦ φ (.inl (NumberField.InfinitePlace.mk (Φ τ))) =
      tests.twistedTest τ ∘ signaturePlaceChart D C τ :=
  Equiv.piCongrLeft_apply_apply (fun v => PlaceGroupPoints F Gd (.inl v) → ℂ)
    (signaturePlaces hΦ) (fun t => tests.twistedTest t ∘ signaturePlaceChart D C t) τ

theorem signatureDivisionTests_chart (τ : E →+* ℝ) :
    signatureDivisionTests D C tests hΦ φ (.inl (NumberField.InfinitePlace.mk (Φ τ))) ∘
      (signaturePlaceChart D C τ).symm = tests.twistedTest τ := by
  rw [signatureDivisionTests_apply]
  funext x
  simp only [Function.comp_apply, ContinuousMulEquiv.apply_symm_apply]

theorem signatureDivisionTests_archimedean (hG : IsConnectedReductive Gd)
    (w : NumberField.InfinitePlace F) :
    IsArchimedeanTestAt F Gd w (signatureDivisionTests D C tests hΦ φ (.inl w)) := by
  obtain ⟨τ, rfl⟩ := (signaturePlaces hΦ).surjective w
  change IsArchimedeanTestAt F Gd (NumberField.InfinitePlace.mk (Φ τ))
    (signatureDivisionTests D C tests hΦ φ (.inl (NumberField.InfinitePlace.mk (Φ τ))))
  rw [signatureDivisionTests_apply]
  exact (tests.isRealChartTest_twistedTest τ).of_chart hG (signaturePlaceChart D C τ)

end

variable (t : Finset (Global.FinitePlace ℚ))

theorem signatureDivisionTests_elliptic :
    HasEllipticSignatureFactor D C C.distinguished (divisionTestPlaces E F t)
      (signatureDivisionTests D C tests hΦ φ) (μG C.distinguished) := by
  refine ⟨inl_mem_divisionTestPlaces _ _ _ _, ?_⟩
  rw [signatureDivisionTests_chart, realFactorInvolution_distinguished, twistedTest_distinguished]
  exact tests.distinguishedPair.2.2.2.2.2.2.2

variable [∀ τ, (μG τ).IsHaarMeasure] [∀ τ, (μG τ).IsMulRightInvariant]

theorem signatureDivisionTests_associated :
    HasAssociatedRealFactors D C (divisionTestPlaces E F t)
      (signatureDivisionTests D C tests hΦ φ) := by
  intro τ
  have ha := tests.associated_factor (realFactorInvolution D C)
    (realFactorInvolution_distinguished D C) (fun i => realFactorInvolution_of_ne D C i.property) τ
  rw [← signatureDivisionTests_chart D C tests hΦ φ τ] at ha
  exact ⟨_, signaturePlaceChart D C τ, μG τ, inferInstance, inferInstance, _, _,
    inl_mem_divisionTestPlaces _ _ _ _, isRealFactorChart_signaturePlaceChart D C τ, ha⟩

variable [FiniteDimensional ℂ W] [MeasurableSpace Kc]

/-- Extend finite unitary tests by the cohomological test at infinity. -/
def signatureUnitaryTests : ∀ v, PlaceGroupPoints ℚ G₀ v → ℂ
  | .inl w => by
    have hw : w = Rat.infinitePlace := Subsingleton.elim _ _
    subst w
    exact fun u => tests.unitaryTest (D.unitaryArchimedeanChartContinuousEquiv C u)
  | .inr q => f q

omit [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] [Algebra ℚ (Adeles E)]
  [FiniteDimensional F A] [Algebra.IsCentral F A] [∀ τ, (μG τ).IsHaarMeasure]
  [∀ τ, (μG τ).IsMulRightInvariant] in
theorem signatureUnitaryTests_archimedean (hG₀ : IsConnectedReductive G₀)
    (w : NumberField.InfinitePlace ℚ) :
    IsArchimedeanTestAt ℚ G₀ w (signatureUnitaryTests D C tests f (.inl w)) := by
  have hw : w = Rat.infinitePlace := Subsingleton.elim _ _
  subst w
  exact tests.isRealChartTest_unitaryTest.of_chart hG₀ (D.unitaryArchimedeanChartContinuousEquiv C)

variable [BorelSpace Kc] [μU.IsHaarMeasure] [μU.IsMulRightInvariant]
  [∀ i, (ν i).IsHaarMeasure] [∀ i, (ν i).IsMulRightInvariant]
  [FiniteDimensional E A] {r : ℕ} (s : Fin r ≃ (E →+* ℝ))
  {m : Global.FinitePlace ℚ → ℕ} (σ : ∀ q, Fin (m q) ≃ FinitePlacesAbove E q)

/-- Matching at infinity for the regrouped local data. -/
theorem signatureTests_matching :
    IsMatchingAt D (.inl Rat.infinitePlace) (realDivisionMeasure D C s μG)
      (realUnitaryMeasure D C s μU ν)
      (regroupDivisionTest D C s σ (signatureDivisionTests D C tests hΦ φ) (.inl Rat.infinitePlace))
      (signatureUnitaryTests D C tests f (.inl Rat.infinitePlace)) := by
  have he : regroupDivisionTest D C s σ (signatureDivisionTests D C tests hΦ φ)
      (.inl Rat.infinitePlace) = fun y =>
      ∏ i, tests.twistedTest (s i) (realFactorsFinEquiv D C s y i) := by
    funext y
    apply Finset.prod_congr rfl
    intro i _
    exact congrFun (signatureDivisionTests_chart D C tests hΦ φ (s i)) _
  rw [he]
  exact isMatchingAt_archimedeanTests D C s tests

end Langlands.Shimura.HarrisClozel
