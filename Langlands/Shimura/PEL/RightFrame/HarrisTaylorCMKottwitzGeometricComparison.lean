import Langlands.Algebra.CentralSimple.NumberFieldUnitaryConjugateRepresentativesProof
import Langlands.Shimura.PEL.HarrisKottwitzOrdinaryOrbitalComparison
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzNormOne
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzProductHaar

/-! # Geometric comparison for the prescribed Harris orbital values -/

noncomputable section

open MeasureTheory NumberField

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open _root_.Algebra Langlands.BaseChange Langlands.CentralSimple Langlands.Global
  Langlands.QuotientIntegration Langlands.Shimura.KottwitzGlobal Langlands.Shimura.KottwitzReal

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "σ" => D.rationalInvolution

/-- Agreement of normalized stable orbital integrals on every semisimple real class. -/
def HasSameNormalizedStableOrbitalIntegrals
    (μ₁ : Measure (normOne σ)) [μ₁.IsHaarMeasure] (f₁ f₂ : (σ).Points ℝ → ℂ) : Prop :=
  ∀ γ : (σ).Points ℝ, IsSemisimple D C γ → ∀ M : StableClassMeasures D C μ₁ γ,
    M.densityScale = 1 → stableOrbitalIntegral D C M f₁ = stableOrbitalIntegral D C M f₂

set_option maxHeartbeats 600000 in
/-- Agreement of normalized stable orbital integrals implies agreement of geometric sums
at a common finite test and product Haar measure. -/
theorem geometricValue_eq_of_normalizedStableOrbitalIntegrals
    (J : OpenSubgroup (σ).FiniteAdelicPoints)
    (hcovol : UnitarySimilitudeInnerTwistCovolumeStatement)
    (horders : SimilitudeCongruenceVolumeOrderIndependenceStatement)
    (hD : D.IsDivision)
    (μ₁ : Measure (normOne σ)) [μ₁.IsHaarMeasure] {μH : Measure (QuotientPoints σ)}
    (hμ : IsProductHaar σ μ₁ J.toSubgroup μH)
    {f₁ f₂ : (σ).Points ℝ → ℂ} {φ : (σ).FiniteAdelicPoints → ℂ}
    (Γ₁ : GeometricSide σ μH f₁ φ) (Γ₂ : GeometricSide σ μH f₂ φ)
    (hstable : HasSameNormalizedStableOrbitalIntegrals D C μ₁ f₁ f₂) :
    Γ₁.value = Γ₂.value := by
  have hG := D.rationalGroupScheme_isConnectedReductive C
  let : SecondCountableTopology (σ).FiniteAdelicPoints :=
    D.secondCountableTopology_finiteAdelicPoints hD hG
  let : DiscreteTopology (rationalSubgroup σ) := D.kottwitzRationalSubgroup_discrete hD hG
  let : CompactSpace (LeftQuotient (rationalSubgroup σ)) := D.kottwitzQuotient_compact hD hG
  let : MeasurableSpace (σ).FiniteAdelicPoints := borel _
  obtain ⟨μf, hf, _, hhf, _, he⟩ := D.exists_kottwitzFiniteHaar J.toSubgroup J.isOpen hμ
  have hm := he.map_eq
  subst μH
  by_cases hrank : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished
  · exact GeometricSide.value_eq_of_stableOrbitalIntegrals D C hcovol horders
      numberFieldUnitaryConjugateRepresentatives hD hrank μ₁ μf Γ₁ Γ₂ hstable
  · have hn : n = 2 := by
      have h := D.rank_gt_one
      have hu : ¬ 3 ≤ n := fun h => hrank (Or.inl h)
      omega
    have hplace (τ : E →+* ℝ) : τ = C.distinguished := by
      by_contra hτ
      exact hrank (Or.inr ⟨τ, hτ⟩)
    exact GeometricSide.value_eq_of_stableOrbitalIntegrals_rankTwo D C hD hn hplace
      μ₁ μf Γ₁ Γ₂ hstable

/-- Two real tests with the prescribed stable orbital values have the same
geometric sum at a common finite test and product Haar measure. -/
theorem geometricValue_eq_of_prescribedStableValues [Algebra K ℂ]
    (J : OpenSubgroup (σ).FiniteAdelicPoints)
    (hcovol : UnitarySimilitudeInnerTwistCovolumeStatement)
    (horders : SimilitudeCongruenceVolumeOrderIndependenceStatement)
    (hD : D.IsDivision)
    (μ₁ : Measure (normOne σ)) [μ₁.IsHaarMeasure] {μH : Measure (QuotientPoints σ)}
    (hμ : IsProductHaar σ μ₁ J.toSubgroup μH)
    {f₁ f₂ : (σ).Points ℝ → ℂ} {φ : (σ).FiniteAdelicPoints → ℂ}
    (h₁ : HasStableOrbitalValues D C ρ μ₁ f₁) (h₂ : HasStableOrbitalValues D C ρ μ₁ f₂)
    (Γ₁ : GeometricSide σ μH f₁ φ) (Γ₂ : GeometricSide σ μH f₂ φ) :
    Γ₁.value = Γ₂.value := by
  refine geometricValue_eq_of_normalizedStableOrbitalIntegrals D C J hcovol horders
    hD μ₁ hμ Γ₁ Γ₂ ?_
  intro γ hγ M _
  classical
  by_cases hell : IsElliptic D C γ
  · rw [(h₁ γ hγ M).2.2 hell, (h₂ γ hγ M).2.2 hell]
  · rw [(h₁ γ hγ M).2.1 hell, (h₂ γ hγ M).2.1 hell]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
