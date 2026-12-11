import Langlands.Covering.GenuineArchimedeanCompactIntegral
import Langlands.Covering.KazhdanPatterson.KPSectionIntertwiningFubini

/-! # Archimedean smoothness of compact section averages -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global

universe u v

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* AdelicGL K r) (H S : Subgroup E) (hB : H ≤ borelPreimage p)
  (χ : H →* ℂˣ)

local notation "Q" => H ⧸ S.subgroupOf H
local notation "rep" => kpCosetRepresentative H S

private local instance : MeasurableSpace Q := borel _
private local instance : BorelSpace Q := ⟨rfl⟩

omit [IsTopologicalGroup E] in
private theorem isArchimedeanSlice_kpSectionAverageIntegrand (f : E → ℂ) (q : Q) (e : E)
    {h : ArchimedeanGL.SmoothFunctions K r} (hh : IsArchimedeanSlice p f ((rep q : E) * e) h.val) :
    IsArchimedeanSlice p (fun g => kpSectionAverageIntegrand p H S hB χ f g q) e
      ((kpSectionFactor p H hB χ (rep q))⁻¹ • h).val := by
  filter_upwards [hh] with y hy x hx
  change (kpSectionFactor p H hB χ (rep q))⁻¹ * f ((rep q : E) * (e * y)) =
    (kpSectionFactor p H hB χ (rep q))⁻¹ * h.val x
  rw [← mul_assoc, hy x hx]

/-- Averaging over the compact quotient preserves smoothness in the
archimedean directions for smooth finite-level sections. -/
def KPSectionAverageSmoothStatement (μ : Measure Q) : Prop :=
  have := ‹IsTopologicalGroup E›
  IsLocalHomeomorph p → CompactSpace Q → IsFiniteMeasure μ →
  (∀ a ∈ H, ∀ b ∈ H, a * b = b * a) → Continuous (kpSectionFactor p H hB χ) →
  ∀ f : E → ℂ, IsArchimedeanSmooth p f → HasFiniteLevel p f →
    (∀ h : H, (h : E) ∈ S → ∀ e, f ((h : E) * e) = kpSectionFactor p H hB χ h * f e) →
    IsArchimedeanSmooth p (kpSectionAverage p H S hB χ μ f)

theorem kpSectionAverageSmooth (μ : Measure Q) : KPSectionAverageSmoothStatement p H S hB χ μ := by
  intro hp hQ hμ hH hfactor f hf hlevel hleft
  let : CompactSpace Q := hQ
  let : IsFiniteMeasure μ := hμ
  let φ (q : Q) (e : E) := kpSectionAverageIntegrand p H S hB χ f e q
  have hφ (q : Q) : IsArchimedeanSmooth p (φ q) := by
    intro e
    obtain ⟨h, hh⟩ := hf ((rep q : E) * e)
    exact ⟨_, isArchimedeanSlice_kpSectionAverageIntegrand p H S hB χ f q e hh⟩
  have hder (D : ArchimedeanGL.EnvelopingAlgebra K r) (q : Q) (e : E) :
      envelopingDerivative p D (φ q) e =
        kpSectionAverageIntegrand p H S hB χ (envelopingDerivative p D f) e q := by
    obtain ⟨h, hh⟩ := hf ((rep q : E) * e)
    rw [envelopingDerivative_eq_of_slice hp.isOpenMap D
      (isArchimedeanSlice_kpSectionAverageIntegrand p H S hB χ f q e hh), map_smul]
    change (kpSectionFactor p H hB χ (rep q))⁻¹ * (ArchimedeanGL.envelopingAction K r D h).val 1 =
      (kpSectionFactor p H hB χ (rep q))⁻¹ * envelopingDerivative p D f ((rep q : E) * e)
    rw [envelopingDerivative_eq_of_slice hp.isOpenMap D hh]
  apply archimedeanSmooth_integral (μ := μ) hp φ hφ
  intro D
  simp only [hder]
  exact continuous_kpSectionAverageIntegrand_prod hH
    (fun h hh e => envelopingDerivative_left_mul hp.isOpenMap hf D h _ (hleft h hh) e)
    (adelicCoverEnvelopingDerivativePreservation K r E p hp f hf hlevel D).1 hfactor

end Langlands.KazhdanPatterson
