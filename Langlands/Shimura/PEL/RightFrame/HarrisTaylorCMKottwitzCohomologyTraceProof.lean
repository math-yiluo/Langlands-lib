import Langlands.Shimura.PEL.HarrisKottwitzGeometricInvariance
import Langlands.Shimura.PEL.HarrisKottwitzProductTraceMeasure
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzCentreProjection
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzCohomologyTrace
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzLevelSpectralTrace
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzOrdinaryHeckeComparison
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzProductHaar

/-! # The one-copy automorphic cohomology trace -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open NumberField MeasureTheory Set
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.Global Langlands.GroupScheme Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Classical TensorProduct

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open CompactOpenLevel KottwitzGlobal KottwitzReal LevelHecke

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [_root_.Algebra.IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E (algebraMap L F) τ₀))
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  [Algebra K ℂ] (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (U : SmallCMLevel D)

set_option hygiene false in
local notation "τ" => D.rationalInvolution
local notation "Gℝ" => (τ).Points ℝ
set_option hygiene false in
local notation "Gf" => (τ).FiniteAdelicPoints
local notation "G₁" => normOne D.rationalInvolution
set_option hygiene false in
local notation "H" => QuotientPoints D.rationalInvolution
set_option hygiene false in
local notation "Λ" => rationalSubgroup D.rationalInvolution
set_option hygiene false in
local notation "J" => inverseOpposite U.obj
local notation "Dg" => Fin (2 * (n - 1) + 1)
local notation "z" => D.positiveRealScalarStabilizer C
local notation "hz" => D.positiveRealScalarStabilizer_commute C
local notation "ha" => D.positiveRealScalarStabilizer_ad C
local notation "P" => D.archimedeanPair C

private local instance : MeasurableSpace Gf := borel Gf
private local instance : BorelSpace Gf := ⟨rfl⟩

section OrdinaryLevel

variable (χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ)
  {R : Type} [CommRing R] (ι : R →+* ℂ) (w : LevelHeckeAlgebra R (inverseOpposite U.obj).subgroup)

local notation "α" => D.kottwitzPositiveScalarCharacter χ
local notation "Wα" => D.coefficientCharacterVectors C z α⁻¹ ρ
local notation "κξ" => D.coefficientCharacterKAction C z α⁻¹ hz ρ
local notation "δξ" => D.coefficientCharacterLieAction C z α⁻¹ ha ρ
local notation "Aα" => D.automorphicCharacterForms C z α
local notation "πA" => D.automorphicCharacterFiniteAction C z α
local notation "ALevel" => fixedVectors (R := ℂ) (V := Aα) πA (J).subgroup
local notation "κLevel" => D.automorphicCharacterLevelKAction C z α hz (J).subgroup
local notation "δLevel" => D.automorphicCharacterLevelLieAction C z α ha (J).subgroup

private local instance : AddCommGroup ALevel := @Submodule.addCommGroup ℂ Aα _ _ _ (ALevel)
private local instance : Module ℂ ALevel := @Submodule.module ℂ Aα _ _ _ (ALevel)

local notation "levelOp(" i ")" => (P).cohomologyMap
  (tensorRightCoefficientIntertwiners (V := ALevel) (W := ALevel)
    (ρV := κLevel) (πV := δLevel) (ρW := κLevel) (πW := δLevel) κξ δξ
    (cmHarrisAutomorphicLevelHecke D C U χ ι w)) i
local notation "trLevel(" i ")" => LinearMap.trace ℂ _ (levelOp(i))

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1000000 in
private theorem ordinaryLevel_alternatingTrace_eq_value
    (hD : D.IsDivision) (hχ : Continuous χ)
    (μ₁ : Measure G₁) [μ₁.IsHaarMeasure] (fInf : TestFunction τ χ) (N : ℕ)
    (hCoeff : HasCentralCharacter τ (D.coefficientRepresentation ρ) χ)
    (hN : 0 < N) (hcov : IsCentrallyCovariant D fInf)
    (htrace : ∀ Q : RealRepresentation.{0, 0, 0, 0} D C,
      HasCentralCharacter τ Q.linearAction χ⁻¹ →
      Q.HasTrace μ₁ fInf.toFun (eulerPoincare D C ρ Q / (N : ℂ)))
    (μH : Measure H) (hprod : IsProductHaar τ μ₁ (J).subgroup μH)
    (Γ : GeometricSide τ μH fInf.toFun (fun y : Gf => ι (w.val (y : _)))) :
    (∑ i : Dg, (-1 : ℂ) ^ i.val * trLevel(i.val)) = (N : ℂ) * Γ.value := by
  cases n with
  | zero => exact (Nat.not_lt_zero 1 D.rank_gt_one).elim
  | succ r =>
    have hG := D.rationalGroupScheme_isConnectedReductive C
    let e := (D.kottwitzNormOneEquiv hD hG).toHomeomorph
    let : T2Space H := e.symm.isEmbedding.t2Space
    let : LocallyCompactSpace H := e.locallyCompactSpace_iff.mp inferInstance
    let : SecondCountableTopology H := e.symm.secondCountableTopology
    let : DiscreteTopology Λ := D.kottwitzRationalSubgroup_discrete hD hG
    let : T2Space (LeftQuotient Λ) := leftQuotient_t2Space Λ Subgroup.isClosed_of_discreteTopology
    let : CompactSpace (LeftQuotient Λ) := D.kottwitzQuotient_compact hD hG
    let : μH.IsHaarMeasure := hprod.isHaarMeasure
    let : μH.IsMulRightInvariant := hprod.isMulRightInvariant
    let : LocallyCompactSpace Gf := (τ).finiteAdelicPoints_locallyCompactSpace
    let : SecondCountableTopology Gf := D.secondCountableTopology_finiteAdelicPoints hD hG
    let fHaar := D.kottwitzFiniteHaar (J).subgroup (J).openSubgroup.isOpen hprod
    let μf : Measure Gf := fHaar.val
    let : μf.IsHaarMeasure := fHaar.prop.1
    have hvol : μf ((J).subgroup : Set Gf) = 1 := fHaar.prop.2.2.2.1
    have hμ : Measure.map (orbitProductCoordinates τ) (μ₁.prod μf) = μH := fHaar.prop.2.2.2.2.map_eq
    let ν : Measure (LeftQuotient Λ) := rationalQuotientMeasure τ μH
    have hν : IsCompatible Λ μH Measure.count ν := rationalQuotientMeasure_isCompatible τ μH
    let : ν.Regular := hν.regular
    let : IsFiniteMeasure ν := ⟨isCompact_univ.measure_lt_top⟩
    let : ν.IsOpenPosMeasure := hν.isOpenPosMeasure
    let S := kottwitzQuotientSpectrum τ μH ν hν
    have hsm (Q : S.summands) : HasMultiplierOneSmoothImages D C
        (multiplierOneMatrixAction D C (quotientLevelSummandRealAction τ μH ν hν S Q (J).openSubgroup)) :=
      hasMultiplierOneSmoothImages_quotientLevelSummand D C μH ν hν S Q (J).openSubgroup
        (J).isCompact μ₁ μf hvol hμ
    exact cmHarrisAutomorphicLevel_heckeTrace_eq_geometricValue D C U ρ χ ι w μH ν hν S hχ hsm
      μ₁ μf hD hG fInf N hN hCoeff hcov htrace hvol hμ Γ

omit [IsCMField F] [IsScalarTower ℚ F A] [Module.Finite K W] in
private theorem ordinaryLevel_trace_eq_zero_of_subsingleton [Subsingleton (ℂ ⊗[K] W)] (i : ℕ) :
    trLevel(i) = 0 := by
  let : Subsingleton Wα := (Subtype.val_injective : Function.Injective
    (Subtype.val : Wα → ℂ ⊗[K] W)).subsingleton
  let : Subsingleton ((P).tensorCohomology (V := ALevel) (W := Wα) κLevel δLevel κξ δξ i) :=
    (P).tensorCohomology_subsingleton_of_subsingleton_right (V := ALevel) (W := Wα)
      κLevel δLevel κξ δξ i
  have hop : levelOp(i) = 0 := Subsingleton.elim _ _
  exact (congrArg (LinearMap.trace ℂ _) hop).trans (map_zero _)

end OrdinaryLevel

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
private theorem continuous_of_centrallyCovariant_of_ne_zero
    {χ : Subgroup.center ((τ).Points ℝ) →* ℂˣ} {fInf : TestFunction τ χ}
    (hcov : IsCentrallyCovariant D fInf) {g₀ : Gℝ} (hg : fInf.toFun g₀ ≠ 0) :
    Continuous χ := by
  have hc : Continuous (fun a : Subgroup.center Gℝ => fInf.toFun (a.val * g₀)) :=
    (continuous_of_isSmoothReal τ fInf.smooth).comp (continuous_subtype_val.mul continuous_const)
  have hv : Continuous (fun a : Subgroup.center Gℝ => (χ a : ℂ)) := by
    have he (a : Subgroup.center Gℝ) : fInf.toFun (a.val * g₀) * (fInf.toFun g₀)⁻¹ = (χ a : ℂ) := by
      rw [hcov a g₀, mul_assoc, mul_inv_cancel₀ hg, mul_one]
    exact (hc.mul (continuous_const (y := (fInf.toFun g₀)⁻¹))).congr he
  rw [Units.continuous_iff]
  exact ⟨hv, by
    simp only [Units.val_inv_eq_inv_val]
    exact hv.inv₀ (fun a => (χ a).ne_zero)⟩

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
private theorem value_eq_zero_of_realTest_zero {μH : Measure H}
    {fInf : Gℝ → ℂ} {φ : Gf → ℂ} (Γ : GeometricSide τ μH fInf φ) (hzero : ∀ x, fInf x = 0) :
    Γ.value = 0 := by
  unfold GeometricSide.value
  apply Finset.sum_eq_zero
  intro i _
  apply mul_eq_zero_of_right
  exact orbitalIntegral_eq_zero_of_forall (rationalPoint τ (Γ.rep i))
    (orbitTest τ fInf φ (Γ.rep i)) (fun _ => by simp only [orbitTest, hzero, zero_mul])
    (Γ.quotientMeasure i)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
private theorem value_transport_finiteTest {μH : Measure H}
    {fInf : Gℝ → ℂ} {φ ψ : Gf → ℂ} (h : φ = ψ) (Γ : GeometricSide τ μH fInf φ) :
    (h ▸ Γ : GeometricSide τ μH fInf ψ).value = Γ.value := by
  cases h
  rfl

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1250000 in
/-- The alternating trace on one copy of automorphic cohomology for the Kottwitz test
with a finite-dimensional algebraic coefficient. -/
theorem cmHarrisKottwitzAutomorphicCohomologyTrace :
    CMHarrisKottwitzAutomorphicCohomologyTraceStatement D C ρ U := by
  intro hD s c p₀ hp Lp Kaway hsplit f R hRF hKR ι hι χ μ₁ hμ₁ fInf N hCoeff hN hcov htrace μH hprod Γ
  let : CharZero R := RingHom.charZero ι
  let w := ordinaryLevelHeckeElement hsplit s c f R
  have htest := finiteTest_eq_ordinaryLevelHeckeElement hsplit s c f ι
  let Γ' : GeometricSide τ μH fInf.toFun (fun y : Gf => ι (w.val (y : _))) := htest ▸ Γ
  have hval : Γ'.value = Γ.value := value_transport_finiteTest D htest Γ
  have hdegree (i : ℕ) := trace_quotientDirectSumHeckeLocalOperator_eq_ordinaryLevel
    D C ρ U χ hsplit s c f ι hι hCoeff i
  by_cases hχ : Continuous χ
  · have hsum := ordinaryLevel_alternatingTrace_eq_value D C ρ U χ ι w hD hχ μ₁ fInf N
      hCoeff hN hcov htrace μH hprod Γ'
    have hsumDegree := Finset.sum_congr (rfl : (Finset.univ : Finset Dg) = Finset.univ) fun i _ =>
      congrArg ((-1 : ℂ) ^ i.val * ·) (hdegree i.val)
    exact hsumDegree.trans (hsum.trans (congrArg ((N : ℂ) * ·) hval))
  · let : Subsingleton (ℂ ⊗[K] W) := by
      rcases subsingleton_or_nontrivial (ℂ ⊗[K] W) with h | h
      · exact h
      · let : Nontrivial (ℂ ⊗[K] W) := h
        exact (hχ (continuous_coefficientCharacter_of_nontrivial D ρ hCoeff)).elim
    have hzero (x : Gℝ) : fInf.toFun x = 0 := by
      by_contra hn
      exact hχ (continuous_of_centrallyCovariant_of_ne_zero D hcov hn)
    have hzeroValue : Γ.value = 0 := value_eq_zero_of_realTest_zero D Γ hzero
    have htr (i : ℕ) := (hdegree i).trans (ordinaryLevel_trace_eq_zero_of_subsingleton D C ρ U χ ι w i)
    calc
      _ = 0 := Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (htr i.val)
      _ = (N : ℂ) * Γ.value := (mul_eq_zero_of_right _ hzeroValue).symm

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
