import Langlands.Shimura.PEL.HarrisSmallOrbitalMeasures
import Langlands.Shimura.PEL.HarrisKottwitzCompactCentralizerHaar

/-!
# Stable orbital integrals on the two Harris presentations

A normalized enumeration on the small presentation gives a normalized
enumeration for the original datum, with the same stable orbital integral
after pulling back the test function.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisSmallUnitaryData

open NumberField KottwitzReal MeasureTheory _root_.Algebra
open Langlands.TraceFormula
open scoped Classical

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n} (S : HarrisSmallUnitaryData D)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ₀" => S.datum.rationalInvolution
local notation "σ" => D.rationalInvolution
local notation "G₀" => AlgebraInvolution.Points σ₀ ℝ
local notation "G" => AlgebraInvolution.Points σ ℝ

variable [Module.Finite ℚ A] [Module.Finite ℚ S.algebra]

/-- Push forward a complete enumeration and its orbital measures at density scale one. -/
def largeNormalizedStableClassMeasures (μ : Measure (normOne σ)) {γ : G₀}
    (M : StableClassMeasures S.datum (S.charts C) (S.smallMeasure μ) γ)
    (hM : M.densityScale = 1) :
    StableClassMeasures D C μ (S.pointEquiv ℝ γ) where
  densityScale := M.densityScale
  densityScale_pos := M.densityScale_pos
  size := M.size
  representatives i := S.pointEquiv ℝ (M.representatives i)
  semisimple i := (S.isSemisimple_pointEquiv_iff C _).mpr (M.semisimple i)
  inStableClass i := (S.isStablyConjugate_pointEquiv_iff _ _).mpr (M.inStableClass i)
  distinct := by
    intro i j hij hc
    exact M.distinct hij ((S.isConj_pointEquiv_iff ℝ _ _).mp hc)
  exhaustive := by
    intro δ hδ
    obtain ⟨δ, rfl⟩ := (S.pointEquiv ℝ).surjective δ
    obtain ⟨i, hi⟩ := M.exhaustive δ ((S.isStablyConjugate_pointEquiv_iff _ _).mp hδ)
    exact ⟨i, (S.isConj_pointEquiv_iff ℝ _ _).mpr hi⟩
  orbital i := S.largeOrbitalMeasures C μ _ (M.orbital i)
  compactForm h := hM.symm ▸ Classical.choice
    (nonempty_normalized_compactFormMeasure D C (S.pointEquiv ℝ γ) h)

set_option maxHeartbeats 600000 in
theorem stableOrbitalIntegral_largeNormalizedStableClassMeasures
    (μ : Measure (normOne σ)) {γ : G₀}
    (M : StableClassMeasures S.datum (S.charts C) (S.smallMeasure μ) γ)
    (hM : M.densityScale = 1) (f : G → ℂ) :
    stableOrbitalIntegral D C (S.largeNormalizedStableClassMeasures C μ M hM) f =
      stableOrbitalIntegral S.datum (S.charts C) M (f ∘ S.pointEquiv ℝ) := by
  unfold stableOrbitalIntegral
  apply Finset.sum_congr rfl
  intro i _
  change centralizerSign D C (S.pointEquiv ℝ (M.representatives i)) *
    orbitalIntegral (normalized σ (S.pointEquiv ℝ (M.representatives i)))
      (S.largeOrbitalMeasures C μ _ (M.orbital i)).quotient
      (orbitalTest D (S.pointEquiv ℝ (M.representatives i)) f) = _
  rw [S.centralizerSign_pointEquiv C, S.orbitalIntegral_largeOrbitalMeasures C]

end Langlands.Shimura.PEL.HarrisSmallUnitaryData
