import Langlands.Shimura.Unitary.HarrisClozelLocalTrace
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceMatching
import Langlands.Shimura.Unitary.HarrisClozelRationalPlaceProduct

/-! # A common trace multiplier for a family of matched tests -/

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
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  (hG₀ : D.rationalUnitaryGroupScheme.IsConnectedReductive)

set_option hygiene false in
local notation "Gd" => divisionGroup (E := F) (A := A)
set_option hygiene false in
local notation "G₀" => D.rationalUnitaryGroupScheme
set_option hygiene false in
local notation "Γ₀" => rationalNormOneSubgroup ℚ G₀
set_option hygiene false in
local notation "AG" => AdelicGroupPoints F Gd
set_option hygiene false in
local notation "H₀" => AdelicGroupPoints ℚ G₀

open Langlands.Shimura.KottwitzLocal Langlands.Algebra
open FiniteUnitary Langlands.Automorphic.GroupSchemeFunctions

local notation "GQ" => divisionRationalGroup D

open Langlands.Global.AdelicFunctoriality
open scoped PlaceFactor

/-- Stable matching for all regular rational unitary elements at one rational place. -/
def IsMatchingAt (v : Place ℚ)
    (mG : Measure (PlaceGroupPoints ℚ GQ v)) (mG' : Measure (PlaceGroupPoints ℚ G₀ v))
    (φ : PlaceGroupPoints ℚ GQ v → ℂ) (f : PlaceGroupPoints ℚ G₀ v → ℂ) : Prop :=
  ∀ (a : Aˣ) (ha : a ∈ D.involution.unitary) (hr : IsRegular F A a)
    {y₀ : PlaceGroupPoints ℚ GQ v}
    (hy₀ : y₀ ∈ placeTwistedFibre D a v)
    (rD : ConjugacyRepresentatives (divisionRationalLocalTwist D v) (placeTwistedFibre D a v))
    (rU : ConjugacyRepresentatives (MonoidHom.id (PlaceGroupPoints ℚ G₀ v))
      (placeUnitaryStableSet D a v))
    (gU : Fin rU.count → PlaceGroupPoints ℚ GQ v)
    (hgU : ∀ l, (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ v)
      (rU.rep l : PlaceGroupPoints ℚ G₀ v) = (gU l)⁻¹ * divisionRationalLocalPoint D v a * gU l),
    IsPlaceStableFibreMatching D ha hr v hy₀ rD rU gU hgU mG mG' φ f

/-- Matching at a rational prime follows from matching above it. -/
theorem isMatchingAt_finite [FiniteDimensional E A] (q : Global.FinitePlace ℚ) {m : ℕ}
    (σ : Fin m ≃ FinitePlacesAbove E q)
    (mG : ∀ i, Measure ((σ i).1.adicCompletion E ⊗[E] A)ˣ) [∀ i, (mG i).IsHaarMeasure]
    [∀ i, (mG i).IsMulRightInvariant]
    (mG' : ∀ i, Measure (D.involution.baseChange ((σ i).1.adicCompletion E)).unitary)
    [∀ i, (mG' i).IsHaarMeasure] [∀ i, (mG' i).IsMulRightInvariant]
    (φ : ∀ i, ((σ i).1.adicCompletion E ⊗[E] A)ˣ → ℂ)
    (f : ∀ i, (D.involution.baseChange ((σ i).1.adicCompletion E)).unitary → ℂ)
    (h : ∀ i (a : Aˣ) (ha : a ∈ D.involution.unitary) (hr : IsRegular F A a),
      IsPlaceFactorStableMatching D ha hr q (σ i) (mG i) (mG' i) (φ i) (f i)) :
    IsMatchingAt D (.inr q)
      (Measure.map (placeFactorsFinEquiv D q σ).symm (Measure.pi mG))
      (Measure.map (placeFactorsUnitaryEquiv D q σ).symm (Measure.pi mG'))
      (fun y => ∏ i, φ i (placeFactorsFinEquiv D q σ y i))
      (fun u => ∏ i, f i (placeFactorsUnitaryEquiv D q σ u i)) := by
  intro a ha hr y₀ hy₀ rD rU gU hgU
  exact isPlaceStableFibreMatching_of_placesAbove D ha hr q σ mG mG' φ f
    (fun i => h i a ha hr) hy₀ rD rU gU hgU

/-- Association at every real embedding gives matching at the rational infinite place. -/
theorem isMatchingAt_real
    {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
    {m : ℕ} (s : Fin m ≃ (E →+* ℝ))
    (mG : Fin m → Measure (ClozelRealPlace.ComplexGroup n)) [∀ i, (mG i).IsHaarMeasure]
    [∀ i, (mG i).IsMulRightInvariant]
    (mG' : ∀ i, Measure (realFactorInvolution D C (s i)).unitary)
    [∀ i, (mG' i).IsHaarMeasure] [∀ i, (mG' i).IsMulRightInvariant]
    (φ : Fin m → ClozelRealPlace.ComplexGroup n → ℂ)
    (f : ∀ i, (realFactorInvolution D C (s i)).unitary → ℂ)
    (h : ∀ i, ClozelRealPlace.IsAssociated (realFactorInvolution D C (s i))
      (mG i) (mG' i) (φ i) (f i)) :
    IsMatchingAt D (.inl Rat.infinitePlace)
      (Measure.map (realFactorsFinEquiv D C s).symm (Measure.pi mG))
      (Measure.map (realFactorsUnitaryEquiv D C s).symm (Measure.pi mG'))
      (fun y => ∏ i, φ i (realFactorsFinEquiv D C s y i))
      (fun u => ∏ i, f i (realFactorsUnitaryEquiv D C s u i)) := by
  intro a ha hr y₀ hy₀ rD rU gU hgU
  exact isPlaceStableFibreMatching_of_realPlaces D C ha hr s mG mG' φ f
    (fun i => isRealFactorStableMatching_of_isAssociated D C ha hr (s i) (h i))
    hy₀ rD rU gU hgU

/-- Once the exceptional rational places and their Haar measures are fixed, a single
nonzero scalar works for all matching tests and all allowed support and signature data. -/
theorem exists_trace_multiplier [IsCMField F] [FiniteDimensional E A]
    (hG : IsConnectedReductive Gd) {T : Finset (Place ℚ)} (hT : divisionBadPlaces D ⊆ T)
    (mD : ∀ i, Measure (PlaceGroupPoints ℚ GQ i)) (hD : ∀ i ∈ T, (mD i).IsHaarMeasure)
    (mU : ∀ i, Measure (PlaceGroupPoints ℚ G₀ i)) (hU : ∀ i ∈ T, (mU i).IsHaarMeasure) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀
    {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
    (_hn : 3 ≤ n ∨ ∃ ρ, ρ ≠ C.distinguished)
    (_hqs : ∀ w : Langlands.Global.FinitePlace E, ¬ IsSplitPlace E F w →
      IsQuasiSplitAt D.toSecondKindInvolution n w)
    (p : Langlands.Global.FinitePlace F) {Δ : Type} [Ring Δ] [IsSimpleRing Δ]
    [Algebra (FiniteCompletion F p) Δ] [FiniteDimensional (FiniteCompletion F p) Δ]
    [Algebra.IsCentral (FiniteCompletion F p) Δ]
    (tp : FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p] Δ)
    (S : Finset (Place F)) (fLocal : (j : Place F) → PlaceGroupPoints F Gd j → ℂ)
    (U : (j : Place F) → Subgroup (PlaceGroupPoints F Gd j))
    (φ : AG → ℂ) (_hφ : IsAdelicTestFunction F Gd φ)
    (hφI : Integrable φ (Measure.haar : Measure AG))
    (_hfac : IsAdelicFactorization F S fLocal U φ)
    (_hsupp : HasRegularTwistedNormSupport D p tp φ)
    (μreal : Measure (ComplexGroup n)) [μreal.IsHaarMeasure] [μreal.IsMulRightInvariant]
    (f : H₀ → ℂ) (_hf : IsAdelicTestFunction ℚ G₀ f)
    (hfI : Integrable f (Measure.haar : Measure H₀))
    (_ha : HasAssociatedRealFactors D C S fLocal)
    (_hep : HasEllipticSignatureFactor D C C.distinguished S fLocal μreal)
    (_hreg : ∀ q : Γ₀, IsUnitaryContributingPoint D hG₀ f q →
      IsRegular F A ((rationalNormOneEquiv D q : D.involution.unitary) : Aˣ))
    (φS : ∀ i, PlaceGroupPoints ℚ GQ i → ℂ) (fS : ∀ i, PlaceGroupPoints ℚ G₀ i → ℂ)
    (_hloc : ∀ v ∈ T, IsMatchingAt D v (mD v) (mU v) (φS v) (fS v))
    (_hφT : IsAdelicFactorization ℚ T φS (divisionGoodLevels D)
      (φ ∘ (divisionRationalAdelicEquiv D).symm))
    (_hfT : IsAdelicFactorization ℚ T fS (unitaryGoodLevels D) f),
    operatorTrace (divisionCanonicalTwistedIntegratedAction D (isDivision_of_divisionRing D) hG φ
        hφI) = c * operatorTrace (canonicalIntegratedAction ℚ G₀ hG₀ f hfI) := by
  have hbad : ∀ i ∉ T, ∃ q : Global.FinitePlace ℚ, i = .inr q ∧ IsDivisionGoodPlace D q :=
    fun _ hi => exists_isDivisionGoodPlace_of_not_mem D (fun h => hi (hT h))
  let NE := AdelicHaarFactors.ofLocalMeasures ℚ GQ (divisionGoodLevels D) T mD hD
    (isOpen_divisionGoodLevels D) (by
      intro i hi
      obtain ⟨q, rfl, hq⟩ := hbad i hi
      exact isCompact_divisionGoodLevels D hq)
    (isUniformlyIntegral_divisionGoodLevels D)
    (fun S => isOpen_forall_atPlace_mem_divisionGoodLevels D S)
  let NF := AdelicHaarFactors.ofLocalMeasures ℚ G₀ (unitaryGoodLevels D) T mU hU
    (isOpen_unitaryGoodLevels D) (by
      intro i hi
      obtain ⟨q, rfl, hq⟩ := hbad i hi
      exact isCompact_unitaryGoodLevels D hq)
    (isUniformlyIntegral_unitaryGoodLevels D)
    (fun S => isOpen_forall_atPlace_mem_unitaryGoodLevels D S)
  refine ⟨fibreWeightConstant D NE NF / 2,
    div_ne_zero (fibreWeightConstant_ne_zero D NE NF) two_ne_zero, ?_⟩
  intro Φ C hn hqs p Δ _ _ _ _ _ tp S fLocal U φ hφ hφI hfac hsupp μreal _ _ f hf hfI ha hep hreg
    φS fS hloc hφT hfT
  have hgood : ∀ q : Global.FinitePlace ℚ, (.inr q : Place ℚ) ∉ T → IsDivisionGoodPlace D q := by
    intro q hq
    obtain ⟨r, hr, hgood⟩ := hbad _ hq
    cases hr
    exact hgood
  have hm : HasPlaceMatching D NE NF φS fS := by
    intro δ hδ hr v hv y₀ hy₀ rD rU gU hgU
    unfold NE NF
    rw [AdelicHaarFactors.ofLocalMeasures_localMeasure_of_mem _ _ _ _ _ _ _ _ _ _ hv,
      AdelicHaarFactors.ofLocalMeasures_localMeasure_of_mem _ _ _ _ _ _ _ _ _ _ hv]
    exact hloc v hv _ hδ hr hy₀ rD rU gU hgU
  rw [div_mul_eq_mul_div]
  exact divisionTwistedTrace_eq_scaled_unitaryTrace_of_placeMatching D hG₀ C hn hqs hG p tp S
    fLocal U φ hφ hφI hfac hsupp μreal f hf hfI ha hep hreg NE NF
    (fun w => hT (inl_mem_divisionBadPlaces D w)) hgood φS fS hm hφT hfT

end Langlands.Shimura.HarrisClozel
