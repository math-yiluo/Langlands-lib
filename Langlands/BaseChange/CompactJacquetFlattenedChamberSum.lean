import Langlands.BaseChange.CompactJacquetFlattenedChamber
import Langlands.BaseChange.CompactJacquetProductSlopePartition

/-! # The sum of flattened Jacquet chamber integrals -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open Correspondence GeneralLinear Geometric HarmonicAnalysis JacquetLanglands MeasureTheory
  RankinSelberg TraceFormula TwistedVanDijk Unramified
open scoped BigOperators

universe u uV

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {n : ℕ}
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V)
  (κ : F.Carrierˣ →* Circle) (hκ : Continuous κ)
  (A : Module.End ℂ V) (hA : IsKappaIntertwiner κ ρ A)

local notation "T" => LocalFieldData.ofInstances F.Carrier
local notation "ρJ" => fun D : BlockShape (n + 1) => LocalFieldData.normalizedJacquet T D ρ
local notation "AJ" => fun D : BlockShape (n + 1) => kappaNormalizedJacquetEnd D hA
local notation "μ" => orbitalDescentLeviHaar F.Carrier
local notation "fJ" => fun D : BlockShape (n + 1) => kappaParabolicConstantTerm F.Carrier D κ hκ

/-- Evaluating the coarse Jacquet twisted trace on the outer constant term gives
the sum of the flattened Jacquet character integrals over refinement chambers. -/
def CompactJacquetFlattenedChamberSumStatement : Prop :=
  ∀ (hJ : ∀ D, IsAdmissible (ρJ D))
    (Θ : ∀ D : BlockShape (n + 1), D.Levi F.Carrier → ℂ),
    (∀ D, IsTwistedCharacterFunction (ρJ D) (hJ D) (AJ D) (Θ D)) →
    ∀ B : BlockShape (n + 1),
      IsFiniteLength (_root_.MonoidAlgebra ℂ (B.Levi F.Carrier)) (ρJ B).asModule →
      ∀ f : SchwartzBruhat (GeneralLinear (n + 1) F.Carrier),
        twistedDistribution (μ B) (ρJ B) (hJ B) (AJ B) (fJ B f) =
          ∑' S : BlockRefinement B, ∫ m in compactJacquetFlattenedChamber B S,
            fJ (B.flatten S) f m * Θ (B.flatten S) m ∂μ (B.flatten S)

private theorem exists_succBlockShape (B : BlockShape (n + 1)) :
    ∃ (k : ℕ) (r : Fin k → ℕ) (hr : ∑ i, (r i + 1) = n + 1), succBlockShape r hr = B := by
  let r (i : Fin B.length) := B.size i - 1
  have hrSize (i : Fin B.length) : r i + 1 = B.size i := Nat.sub_add_cancel (B.positive i)
  have hr : ∑ i, (r i + 1) = n + 1 := by simp only [hrSize, B.sum_eq]
  exact ⟨B.length, r, hr, BlockShape.ext_of_size rfl hrSize⟩

set_option maxHeartbeats 1600000 in
theorem compactJacquetFlattenedChamberSum :
    CompactJacquetFlattenedChamberSumStatement F ρ κ hκ A hA := by
  intro hJ Θ hΘ B hlen f
  obtain ⟨k, r, hr, rfl⟩ := exists_succBlockShape B
  let B := succBlockShape r hr
  let _ : (orbitalDescentLeviHaar F.Carrier B).IsHaarMeasure :=
    orbitalDescentLeviHaar_isHaarMeasure F.Carrier B
  let U (S : BlockRefinement B) := compactJacquetProductSaturation (F := F.Carrier) B S
  let φ (x : B.Levi F.Carrier) := fJ B f x * Θ B x
  have hφ : Integrable φ (μ B) := by
    simpa only [φ, smul_eq_mul] using
      ((hΘ B).apply_haar (μ B)).1.integrable_smul_left_of_hasCompactSupport
        (𝕜 := ℂ) (fJ B f).continuous (fJ B f).hasCompactSupport
  have hsum : μ B = Measure.sum (fun S : BlockRefinement B => (μ B).restrict (U S)) := by
    rw [orbitalDescentLeviHaar_eq_pi_sphericalHaar F hr]
    exact compactJacquetProductSlopePartition B (fun i => sphericalHaar F (r i))
  calc
    _ = ∫ x, φ x ∂μ B := ((hΘ B).apply_haar (μ B)).2 _
    _ = ∑' S : BlockRefinement B, ∫ x in U S, φ x ∂μ B := by
      have he := integral_sum_measure (hsum ▸ hφ)
      rwa [← hsum] at he
    _ = _ := tsum_congr fun S =>
      compactJacquetFlattenedChamberIntegral F r hr S ρ κ hκ A hA
        (hJ B) (hJ (B.flatten S)) hlen (Θ B) (Θ (B.flatten S))
        (hΘ B) (hΘ (B.flatten S)) f

end Langlands.BaseChange
