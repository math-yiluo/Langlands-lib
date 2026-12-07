import Langlands.Shimura.PEL.HarrisOnePlaceDiscreteSeriesStatement
import Langlands.Shimura.PEL.HarrisKottwitzArchimedeanFactorReduction
import Langlands.Shimura.PEL.HarrisKottwitzMatrixPacketParameters
import Langlands.Shimura.PEL.HarrisKottwitzMatrixMultiplicityPacket
import Langlands.Shimura.PEL.HarrisDiscreteSeriesPacketCountStatement
import Langlands.Shimura.PEL.HarrisKottwitzDistinguishedPacketComparison

/-! # Reduction of the Harris packet count to the one-place classification

See `HarrisKottwitzOnePlaceReduction.md`.
-/

noncomputable section

open NumberField Algebra MeasureTheory Langlands.Archimedean Langlands.Archimedean.Kostant
open scoped BigOperators Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "U₁" => ↥(HarrisUnitaryGroup n Unit ())
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "V" => ℂ ⊗[L] W
local notation "ξ" => (coefficientDualLie D ρ).comp (normOneLieInclusion D C)
local notation "η" => harrisNormOneMatrixCentralCharacter D C

/-- The distinguished-place data of the dual coefficient: a weakly decreasing integral weight
`wt`, the exponent `∑ wt` of the restricted central character on the circle of the distinguished
factor, and the lower Verma character of the reversed weight on the whole dual coefficient at the
distinguished factor. -/
theorem exists_harrisDistinguishedOnePlaceParameters (hr : 3 ≤ n ∨ ∃ i, i ≠ d)
    (χ : Subgroup.center G →* ℂˣ) (hρ : IsIrreducibleCoefficient D ρ)
    (hχ : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ) :
    ∃ wt : Fin n → ℤ, Antitone wt ∧
      (∀ (t : Circle) (z : Subgroup.center U₁),
        (z.val.val : Unit → M) () = (t : ℂ) • 1 →
          ((η hr χ⁻¹).comp (harrisMatrixDistinguishedCenterInclusion n d)) z =
            Circle.toUnits t ^ (∑ p, wt p)) ∧
      ∀ z : VermaGL.center n,
        UniversalEnvelopingAlgebra.lift ℂ
            (((ξ).comp (harrisFactorLieInclusion n d)).comp (harrisMatrixPlaceLie n Unit ())) z =
          VermaShifted.character n (fun p => (wt p.rev : ℂ)) z • 1 := by
  let : FiniteDimensional L W := harrisIrreducibleCoefficientFinite D ρ hρ
  obtain ⟨f, wt, hf, hmono, -⟩ := exists_harrisCoefficientDualIntegralHighestWeight D C ρ hρ
  refine ⟨wt d, hmono d, ?_, ?_⟩
  · intro t z hz
    obtain ⟨z₀, hν, hM, hchar⟩ :=
      harrisNormOneMatrixCenterEquiv_spec D C hr (harrisMatrixDistinguishedCenterInclusion n d z)
    rw [MonoidHom.comp_apply, hchar]
    refine inv_centralCharacter_eq_zpow_sum_harrisCoefficientDualHighestWeight D C ρ
      χ hχ f wt hf z₀ hν d t ?_
    intro j
    rw [hM]
    change (Pi.mulSingle d ((z.val.val : Unit → M) ()) : I → M) j = _
    rw [hz]
    by_cases hj : j = d
    · subst hj
      simp
    · simp [hj]
  · intro z
    have hcomp : ((ξ).comp (harrisFactorLieInclusion n d)).comp (harrisMatrixPlaceLie n Unit ()) =
        (ξ).comp (harrisMatrixPlaceLie n I d) := by
      rw [← harrisFactorLieInclusion_comp_harrisMatrixPlaceLie n d]
      rfl
    rw [hcomp]
    obtain ⟨c, hc⟩ := exists_lift_coefficientDual_harrisMatrixPlace_eq_smul D C ρ hρ d z
    have hfchar :
        UniversalEnvelopingAlgebra.lift ℂ ((ξ).comp (harrisMatrixPlaceLie n I d)) z f =
          VermaShifted.character n (fun p => (wt d p.rev : ℂ)) z • f :=
      harrisCoefficientDualMatrixLie_lowerVermaCharacter_apply D C ρ f wt hf d z
    rw [hc] at hfchar
    have hcv : c = VermaShifted.character n (fun p => (wt d p.rev : ℂ)) z :=
      smul_left_injective ℂ hf.1 (by simpa using hfchar)
    rw [hc, hcv]

/-- Two Weyl coset types of the same rank `n` are in bijection: both have `n` elements. -/
theorem nonempty_harrisWeylQuotient_equiv {J₁ J₂ : Type*} (j₁ : J₁) (j₂ : J₂) (hn : 0 < n) :
    Nonempty (HarrisWeylQuotient j₁ hn ≃ HarrisWeylQuotient j₂ hn) := by
  have h₁ := harrisWeylQuotientCard j₁ hn
  have h₂ := harrisWeylQuotientCard j₂ hn
  have : Finite (HarrisWeylQuotient j₁ hn) :=
    Nat.finite_of_card_ne_zero (by rw [h₁]; exact hn.ne')
  have : Finite (HarrisWeylQuotient j₂ hn) :=
    Nat.finite_of_card_ne_zero (by rw [h₂]; exact hn.ne')
  exact ⟨(Finite.equivFinOfCardEq h₁).trans (Finite.equivFinOfCardEq h₂).symm⟩

local notation "G₁" => ↥(normOne σ)

/-- The Weyl parametrization of the Harris packet follows from the one-place classification. -/
theorem harrisDiscreteSeriesWeylParametrization_of_onePlace
    (hOne : HarrisOnePlaceDiscreteSeriesStatement.{a,h}) :
    HarrisDiscreteSeriesWeylParametrizationStatement.{u,v,w,a,h} D C ρ := by
  intro hr hρ μ hμ χ hχ
  let : FiniteDimensional L W := harrisIrreducibleCoefficientFinite D ρ hρ
  let : Nontrivial V := nontrivial_of_isIrreducibleCoefficient D ρ hρ
  obtain ⟨wt, hanti, hη, hξ⟩ :=
    exists_harrisDistinguishedOnePlaceParameters D C ρ hr χ hρ hχ
  have : LocallyCompactSpace U₁ := locallyCompactSpace_harrisUnitaryGroup
  let μ₁ : Measure U₁ := Measure.haar
  have : μ₁.IsHaarMeasure := inferInstanceAs (Measure.haar.IsHaarMeasure)
  have hn : 0 < n := lt_trans Nat.zero_lt_one C.rank_gt_one
  obtain ⟨e₁⟩ := harrisDistinguishedPacketComparison D C ρ hr μ hμ μ₁ this χ hρ hχ
  obtain ⟨e₂⟩ := hOne n hn μ₁ ((η hr χ⁻¹).comp (harrisMatrixDistinguishedCenterInclusion n d))
    ((ξ).comp (harrisFactorLieInclusion n d)) wt hanti hη hξ
  obtain ⟨e₃⟩ := nonempty_harrisWeylQuotient_equiv () d hn
  exact ⟨e₁.trans (e₂.trans e₃)⟩

/-- Kottwitz's archimedean factor identity for the Harris signatures follows from the one-place
classification. -/
theorem harrisArchimedeanFactor_of_onePlace
    (hOne : HarrisOnePlaceDiscreteSeriesStatement.{a,h}) :
    HarrisArchimedeanFactorStatement.{u,v,w,a,h} D C ρ :=
  harrisArchimedeanFactorReduction D C ρ
    (harrisDiscreteSeriesWeylParametrization_of_onePlace D C ρ hOne)

/-- The Harris packet count follows from the one-place classification. -/
theorem harrisDiscreteSeriesPacketCount_of_onePlace [FiniteDimensional L W]
    (hOne : HarrisOnePlaceDiscreteSeriesStatement.{a,h}) :
    HarrisDiscreteSeriesPacketCountStatement.{u,v,w,a,h} D C ρ := by
  intro hr hρ χ hχ μ hμ m packet hSep hMem hCover
  have hWeyl := harrisDiscreteSeriesWeylParametrization_of_onePlace D C ρ hOne
  have h := harrisArchimedeanFactorReduction D C ρ hWeyl hr hρ μ hμ χ m packet hχ hSep hMem hCover
  simpa only [harrisKottwitzComponentCount D C hr, mul_one] using h

/-- **Reduction of the Harris packet count to the one-place classification.** The one-place
classification `HarrisOnePlaceDiscreteSeriesStatement` (Harish-Chandra's classification of the
discrete series of `U(n-1,1)` with a given infinitesimal and central character) implies the packet
count `HarrisDiscreteSeriesPacketCountStatement`. -/
def HarrisOnePlacePacketCountReductionStatement [FiniteDimensional L W] : Prop :=
  HarrisOnePlaceDiscreteSeriesStatement.{a,h} →
    HarrisDiscreteSeriesPacketCountStatement.{u,v,w,a,h} D C ρ

theorem harrisOnePlacePacketCountReduction [FiniteDimensional L W] :
    HarrisOnePlacePacketCountReductionStatement.{u,v,w,a,h} D C ρ :=
  fun hOne => harrisDiscreteSeriesPacketCount_of_onePlace D C ρ hOne

end Langlands.Shimura.KottwitzReal
