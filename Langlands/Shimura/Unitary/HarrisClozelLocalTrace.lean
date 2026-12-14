import Langlands.Shimura.Unitary.HarrisClozelSignatureTrace
import Langlands.Shimura.Unitary.HarrisClozelTotalWeightScaling
import Langlands.TraceFormula.DivisionAlgebraCuspidalRangeProductTraceComparisonReduction
import Langlands.Analysis.OperatorTraceProof

/-! # From stable local matching to the trace identity -/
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
local notation "N₀" => normOneSubgroup ℚ G₀
set_option hygiene false in
local notation "Γ₀" => rationalNormOneSubgroup ℚ G₀
set_option hygiene false in
local notation "AG" => AdelicGroupPoints F Gd
set_option hygiene false in
local notation "H₀" => AdelicGroupPoints ℚ G₀

open Langlands.Shimura.KottwitzLocal Langlands.Algebra
open FiniteUnitary Langlands.Automorphic.GroupSchemeFunctions

local notation "GQ" => divisionRationalGroup D
local notation "AQ" => AdelicGroupPoints ℚ GQ

/-- Stable fibre matching at each exceptional rational place for every regular
unitary twisted norm and every choice of representatives and conjugators. -/
def HasPlaceMatching {S : Finset (Place ℚ)}
    (NE : AdelicHaarFactors ℚ GQ (divisionGoodLevels D) S)
    (NF : AdelicHaarFactors ℚ G₀ (unitaryGoodLevels D) S)
    (φS : ∀ i, PlaceGroupPoints ℚ GQ i → ℂ) (fS : ∀ i, PlaceGroupPoints ℚ G₀ i → ℂ) : Prop :=
  ∀ (δ : Aˣ) (ha : D.involution.twistedNorm δ ∈ D.involution.unitary)
    (hr : IsRegular F A (D.involution.twistedNorm δ)),
    ∀ v ∈ S, ∀ {y₀ : PlaceGroupPoints ℚ GQ v}
      (hy₀ : y₀ ∈ placeTwistedFibre D (D.involution.twistedNorm δ) v)
      (rD : ConjugacyRepresentatives (divisionRationalLocalTwist D v)
        (placeTwistedFibre D (D.involution.twistedNorm δ) v))
      (rU : ConjugacyRepresentatives (MonoidHom.id (PlaceGroupPoints ℚ G₀ v))
        (placeUnitaryStableSet D (D.involution.twistedNorm δ) v))
      (gU : Fin rU.count → PlaceGroupPoints ℚ GQ v)
      (hgU : ∀ l, (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ v)
        (rU.rep l : PlaceGroupPoints ℚ G₀ v) =
          (gU l)⁻¹ * divisionRationalLocalPoint D v (D.involution.twistedNorm δ) * gU l),
      IsPlaceStableFibreMatching D ha hr v hy₀ rD rU gU hgU (NE.localMeasure v)
        (NF.localMeasure v) (φS v) (fS v)

/-- Passage from local matching to the weight hypothesis with the Haar normalization
absorbed into the unitary test. -/
theorem HasPlaceMatching.weights [FiniteDimensional E A]
    {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
    (hG : IsConnectedReductive Gd)
    (φ : C_c(AG, ℂ)) {S : Finset (Place ℚ)}
    (NE : AdelicHaarFactors ℚ GQ (divisionGoodLevels D) S)
    (NF : AdelicHaarFactors ℚ G₀ (unitaryGoodLevels D) S)
    (hS : ∀ w, (.inl w : Place ℚ) ∈ S)
    (hSgood : ∀ q : Global.FinitePlace ℚ, (.inr q : Place ℚ) ∉ S → IsDivisionGoodPlace D q)
    (φS : ∀ i, PlaceGroupPoints ℚ GQ i → ℂ) (fS : ∀ i, PlaceGroupPoints ℚ G₀ i → ℂ)
    (hloc : HasPlaceMatching D NE NF φS fS)
    (hφ : IsAdelicFactorization ℚ S φS (divisionGoodLevels D)
      (φ ∘ (divisionRationalAdelicEquiv D).symm))
    (f : H₀ → ℂ) (hf : IsAdelicFactorization ℚ S fS (unitaryGoodLevels D) f) :
    HasMatchingUnitaryWeights D hG₀ hG φ (fun x => fibreWeightConstant D NE NF * f x) := by
  have : (Measure.haar : Measure AG).IsMulRightInvariant := adelicHaarUnimodularity.2 F Gd hG
  have : (Measure.haar : Measure AQ).IsMulRightInvariant :=
    isMulRightInvariant_of_continuousMulEquiv (divisionRationalAdelicEquiv D).symm
      (Measure.haar : Measure AG) _
  have : (Measure.haar : Measure H₀).IsMulRightInvariant := adelicHaarUnimodularity.2 ℚ G₀ hG₀
  have : (Measure.haar : Measure N₀).IsMulRightInvariant :=
    normOneHaarRightInvariant ℚ G₀ hG₀.smooth hG₀.connectedSpace
  intro δ hr q hq μF _ _ _ νF hνF
  have ha := twistedNorm_mem_unitary_of_rational D δ hq
  exact divisionFibreTotalWeight_eq_unitaryContributingTotalWeight_const_mul D hG₀ δ C hG ha
    hq μF νF hνF φ NE NF hS hSgood φS fS (hloc δ ha hr.out) hφ f hf

omit [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] [IsScalarTower E F A]
    [FiniteDimensional F A] [Algebra.IsCentral F A] [Algebra ℚ (Adeles E)] in
private theorem scaledUnitaryTest (f : H₀ → ℂ) (hf : IsAdelicTestFunction ℚ G₀ f) (c : ℂ) :
    IsAdelicTestFunction ℚ G₀ (fun x => c * f x) := by
  obtain ⟨⟨hc, hs, L, hLo, hL⟩, hk, L', hL'o, hL'⟩ := hf
  refine ⟨⟨continuous_const.mul hc, ?_, L, hLo, ?_⟩,
    HasCompactSupport.mul_left (f := fun _ => c) hk, L', hL'o, ?_⟩
  · intro b
    exact (InfinitePlotSmoothFunctions ℚ G₀).smul_mem c (hs b)
  · exact fun l hl g => congrArg (c * ·) (hL l hl g)
  · exact fun l hl g => congrArg (c * ·) (hL' l hl g)

/-- The twisted trace is the product of the unitary trace with the Haar and centre
normalization constant and the obstruction factor `1/2`. -/
theorem divisionTwistedTrace_eq_scaled_unitaryTrace_of_placeMatching
    [IsCMField F] [FiniteDimensional E A]
    {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
    (hn : 3 ≤ n ∨ ∃ ρ, ρ ≠ C.distinguished)
    (hqs : ∀ w : Langlands.Global.FinitePlace E, ¬ IsSplitPlace E F w →
      IsQuasiSplitAt D.toSecondKindInvolution n w)
    (hG : IsConnectedReductive Gd)
    (p : Langlands.Global.FinitePlace F) {Δ : Type} [Ring Δ] [IsSimpleRing Δ]
    [Algebra (FiniteCompletion F p) Δ] [FiniteDimensional (FiniteCompletion F p) Δ]
    [Algebra.IsCentral (FiniteCompletion F p) Δ]
    (tp : FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p] Δ)
    (S : Finset (Place F)) (fLocal : (j : Place F) → PlaceGroupPoints F Gd j → ℂ)
    (U : (j : Place F) → Subgroup (PlaceGroupPoints F Gd j))
    (φ : AG → ℂ) (hφ : IsAdelicTestFunction F Gd φ)
    (hφI : Integrable φ (Measure.haar : Measure AG))
    (hfac : IsAdelicFactorization F S fLocal U φ)
    (hsupp : HasRegularTwistedNormSupport D p tp φ)
    (μreal : Measure (ComplexGroup n)) [μreal.IsHaarMeasure] [μreal.IsMulRightInvariant]
    (f : H₀ → ℂ) (hf : IsAdelicTestFunction ℚ G₀ f)
    (hfI : Integrable f (Measure.haar : Measure H₀))
    (ha : HasAssociatedRealFactors D C S fLocal)
    (hep : HasEllipticSignatureFactor D C C.distinguished S fLocal μreal)
    (hreg : ∀ q : Γ₀, IsUnitaryContributingPoint D hG₀ f q →
      IsRegular F A ((rationalNormOneEquiv D q : D.involution.unitary) : Aˣ))
    {T : Finset (Place ℚ)}
    (NE : AdelicHaarFactors ℚ GQ (divisionGoodLevels D) T)
    (NF : AdelicHaarFactors ℚ G₀ (unitaryGoodLevels D) T)
    (hT : ∀ w, (.inl w : Place ℚ) ∈ T)
    (hTgood : ∀ q : Global.FinitePlace ℚ, (.inr q : Place ℚ) ∉ T → IsDivisionGoodPlace D q)
    (φS : ∀ i, PlaceGroupPoints ℚ GQ i → ℂ) (fS : ∀ i, PlaceGroupPoints ℚ G₀ i → ℂ)
    (hloc : HasPlaceMatching D NE NF φS fS)
    (hφT : IsAdelicFactorization ℚ T φS (divisionGoodLevels D)
      (φ ∘ (divisionRationalAdelicEquiv D).symm))
    (hfT : IsAdelicFactorization ℚ T fS (unitaryGoodLevels D) f) :
    operatorTrace (divisionCanonicalTwistedIntegratedAction D (isDivision_of_divisionRing D) hG φ
        hφI) =
      fibreWeightConstant D NE NF * operatorTrace (canonicalIntegratedAction ℚ G₀ hG₀ f hfI) / 2 := by
  let c := fibreWeightConstant D NE NF
  have hcf := scaledUnitaryTest D f hf c
  have hcI := hfI.const_mul c
  have hr : ∀ q : Γ₀, IsUnitaryContributingPoint D hG₀ (fun x => c * f x) q →
      IsRegular F A ((rationalNormOneEquiv D q : D.involution.unitary) : Aˣ) := by
    rintro q ⟨x, hx⟩
    rw [canonicalNormOneAverage_const_mul] at hx
    exact hreg q ⟨x, right_ne_zero_of_mul hx⟩
  have hm := HasPlaceMatching.weights D hG₀ C hG ⟨⟨φ, hφ.1.1⟩, hφ.2.1⟩ NE NF hT hTgood
    φS fS hloc hφT f hfT
  have htr := divisionTwistedTrace_eq_half_unitaryTrace_of_signatureWeights D hG₀ C hn hqs hG
    p tp S fLocal U φ hφ hφI hfac hsupp μreal _ hcf hcI ha hep hr hm
  have htc := (rationalUnitaryCanonicalTraceExpansion D (isDivision_of_divisionRing D) hG₀
    f hf hfI).1
  rw [canonicalIntegratedAction_const_mul ℚ G₀ hG₀ c f hfI hcI, operatorTrace_smul c _ htc] at htr
  exact htr

end Langlands.Shimura.HarrisClozel
