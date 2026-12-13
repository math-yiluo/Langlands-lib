import Langlands.Analysis.Local.CompactFactorizationHaar
import Langlands.Group.GL.LeviCentralQuotientMeasure
import Langlands.Representation.Archimedean.CompactSupportIntegratedAction
import Langlands.Representation.Unitary.CompactTemperedSandwichBound
import Langlands.Shimura.Unitary.HarrisBallSphericalCompactBounds

/-! # Tempered operator bounds along the unitary boost -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped CompactlySupported ENNReal InnerProductSpace
open Langlands.Analysis Langlands.Archimedean

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local notation "G" => HarrisUnitaryGroup (r + 2) I d
local notation "K" => harrisUnitaryCompact (r + 2) I d
local notation "a" => harrisBallBoost I d r

variable [MeasurableSpace (HarrisUnitaryGroup (r + 2) I d)]
  [BorelSpace (HarrisUnitaryGroup (r + 2) I d)]
  (μ : Measure (HarrisUnitaryGroup (r + 2) I d)) [μ.IsHaarMeasure]
  (π : HarrisUnitaryGroup (r + 2) I d →* (E →L[ℂ] E))
  (hc : IsContinuousRepresentation π)

local notation "op" => integratedCompactSupportAction π hc μ

/-- Tempered diagonal coefficients on a dense subspace give exponential bounds
for two fixed compact smoothings of the positive boost. -/
def HarrisBallTemperedSandwichDecayStatement
    [SecondCountableTopology (HarrisUnitaryGroup (r + 2) I d)] [μ.IsMulRightInvariant] : Prop :=
  (∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ) →
    ∀ (V : Submodule ℂ E), Dense (V : Set E) →
      (∀ v ∈ V, ∀ p : ℝ, 2 < p →
        MemLp (fun g => ⟪v, π g v⟫_ℂ) (ENNReal.ofReal p) μ) →
      ∀ s : ℝ, 0 < s → s < (r : ℝ) + 1 →
        ∀ f g : C_c(G, ℂ), ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t →
          ‖op f * π (a t) * op g‖ ≤ B * Real.exp (-s * t)

variable [SecondCountableTopology (HarrisUnitaryGroup (r + 2) I d)] [μ.IsMulRightInvariant]

set_option maxHeartbeats 600000 in
theorem harrisBallTemperedSandwichDecay : HarrisBallTemperedSandwichDecayStatement μ π hc := by
  intro hunit V hV hLp s hs hsr f g
  let : LocallyCompactSpace G := locallyCompactSpace_harrisUnitaryGroup
  let : MeasurableMul₂ G := ⟨continuous_mul.measurable⟩
  let : MeasurableInv G := ⟨continuous_inv.measurable⟩
  let : IsInvInvariant μ := Langlands.isInvInvariant_of_isMulRightInvariant μ
  let : CompactSpace K := compactSpace_harrisUnitaryCompact (r + 2) I d
  let ν : Measure K := haarMeasure ⟨⟨univ, isCompact_univ⟩, by simp⟩
  let : IsProbabilityMeasure ν := ⟨haarMeasure_self⟩
  let : ν.IsMulRightInvariant :=
    Langlands.CompactFactorization.isMulRightInvariant_of_compactSpace ν
  have hm (x : E) : AEStronglyMeasurable (fun z => π z x) μ :=
    (hc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  let w : G → ℝ≥0∞ := harrisBallSphericalWeight s
  obtain ⟨B, hB, hbound⟩ := compactTemperedSandwichBound μ π hunit hm ν
    V hV hLp w (continuous_harrisBallSphericalWeight s)
    (harrisBallSphericalWeight_pos s) (harrisBallSphericalWeight_lt_top s)
    (harrisBallSphericalWeight_inv s) (harrisBallSphericalWeight_product ν s)
    (harrisBallSphericalCompactBounds s) f g f.continuous g.continuous
    f.hasCompactSupport g.hasCompactSupport
  obtain ⟨C, hC, hdecay⟩ := harrisBallSphericalDecay (I := I) (d := d) s hs hsr
  refine ⟨(B * C).toReal, ENNReal.toReal_nonneg, fun t ht => ?_⟩
  have hscaled := (hbound (a t)).trans (mul_le_mul' le_rfl (hdecay t ht))
  have hfinite : B * (C * ENNReal.ofReal (Real.exp (-s * t))) < ⊤ :=
    ENNReal.mul_lt_top hB (ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top)
  have hreal := ENNReal.toReal_mono hfinite.ne hscaled
  rw [← mul_assoc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (norm_nonneg _)] at hreal
  exact hreal

end Langlands.Shimura
