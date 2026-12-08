import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviNormalizer
import Langlands.Representation.NormalizedIntertwining.Archimedean.WeylParabolicIwasawa
import Langlands.Representation.Archimedean.CoordinateIwasawaExchange

/-! # Exchanging the two radicals for a Levi-invariant function -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear MeasureTheory MeasureTheory.Measure BlockShape
open Langlands.Archimedean Langlands.Archimedean.CoordinateIwasawaExchange
open scoped ENNReal NNReal

variable {F : Type} [RCLike F]

local instance glBorelLI {n : ℕ} : MeasurableSpace (Langlands.GeneralLinear n F) := borel _
local instance glBorelSpaceLI {n : ℕ} : BorelSpace (Langlands.GeneralLinear n F) := ⟨rfl⟩
local instance unitsBorelLI : MeasurableSpace (Fˣ) := borel _
local instance unitsBorelSpaceLI : BorelSpace (Fˣ) := ⟨rfl⟩
local instance unitsSecondCountableLI : SecondCountableTopology (Fˣ) :=
  (show Topology.IsEmbedding (Units.val : Fˣ → F) from
    Units.isEmbedding_val₀).isInducing.secondCountableTopology
local instance matrixSecondCountableLI {n : ℕ} :
    SecondCountableTopology (Matrix (Fin n) (Fin n) F) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → F))
local instance matrixLocallyCompactLI {n : ℕ} :
    LocallyCompactSpace (Matrix (Fin n) (Fin n) F) :=
  inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → F))
local instance glSecondCountableLI {n : ℕ} :
    SecondCountableTopology (Langlands.GeneralLinear n F) :=
  (RankinSelberg.isOpenEmbedding_generalLinear_val (K := F) n).isInducing.secondCountableTopology
local instance glLocallyCompactLI {n : ℕ} : LocallyCompactSpace (Langlands.GeneralLinear n F) :=
  (RankinSelberg.isOpenEmbedding_generalLinear_val (K := F) n).locallyCompactSpace
local instance compactSpaceLI {n : ℕ} : CompactSpace (unitaryCompact F n) :=
  isCompact_iff_compactSpace.mp (Stages.isCompact_unitaryCompact' n)

variable [MeasurableSpace F] [BorelSpace F] {N : ℕ}

/-- **Exchange of the radicals of `P_B` and of `w_σ⁻¹ P_{σB} w_σ` for a Levi-invariant function.**
If `Θ` is invariant under left translation by the block Levi `M` of `B` and
`(k, x) ↦ Θ(w⁻¹ u'(x) w k)` is integrable, with `u'(x)` the radical point of `σB`, then
`(k, y) ↦ Θ(u(y) k)` is integrable, with `u(y)` the radical point of `B`, and the two integrals
over `K` and the radical coordinates agree. -/
theorem integral_exchange_leviInvariant (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))
    (μT : Measure Fˣ) [μT.IsHaarMeasure] [SigmaFinite μT] (μ : Measure F) [μ.IsAddHaarMeasure]
    (Θ : Langlands.GeneralLinear N F → ℂ) (hΘm : Measurable Θ)
    (hΘ : ∀ (m : B.Levi F) g, Θ (B.leviEmbedding F m * g) = Θ g)
    (hint : Integrable (fun p : unitaryCompact F N ×
        ((permutedShape B σ).RadicalPatternEntries (fun _ => True) → F) =>
        Θ ((weylRepresentative F B σ)⁻¹ *
          scalarRadicalPattern (permutedShape B σ) (fun _ => True) p.2 *
            weylRepresentative F B σ * p.1.val))
      ((compactHaar N).prod (Measure.pi fun _ => μ))) :
    Integrable (fun q : unitaryCompact F N × (B.RadicalPatternEntries (fun _ => True) → F) =>
        Θ (scalarRadicalPattern B (fun _ => True) q.2 * q.1.val))
      ((compactHaar N).prod (Measure.pi fun _ => μ)) ∧
    ∫ p : unitaryCompact F N × ((permutedShape B σ).RadicalPatternEntries (fun _ => True) → F),
        Θ ((weylRepresentative F B σ)⁻¹ *
          scalarRadicalPattern (permutedShape B σ) (fun _ => True) p.2 *
            weylRepresentative F B σ * p.1.val)
        ∂((compactHaar N).prod (Measure.pi fun _ => μ)) =
      ∫ q : unitaryCompact F N × (B.RadicalPatternEntries (fun _ => True) → F),
        Θ (scalarRadicalPattern B (fun _ => True) q.2 * q.1.val)
        ∂((compactHaar N).prod (Measure.pi fun _ => μ)) := by
  let μG : Measure (Langlands.GeneralLinear N F) := Measure.haar
  have : μG.IsMulRightInvariant := isMulRightInvariant_archimedeanGL F N μG
  obtain ⟨c, hc, hP⟩ := exists_lintegral_parabolic μG μT μ
  have hQ := lintegral_weyl_parabolic μG μT μ c hP B σ
  obtain ⟨β, hβc, hβ⟩ := exists_levi_normalizer B μT μ
  set w := weylRepresentative F B σ
  let A' := permutedShape B σ
  have hκ : Measurable (Subtype.val : unitaryCompact F N → Langlands.GeneralLinear N F) :=
    measurable_subtype_coe
  have hbX : Measurable fun x : A'.RadicalPatternEntries (fun _ => True) → F =>
      w⁻¹ * scalarRadicalPattern A' (fun _ => True) x * w :=
    ((continuous_const.mul (continuous_scalarRadicalPattern _ _)).mul continuous_const).measurable
  have hbY : Measurable (scalarRadicalPattern (F := F) B (fun _ => True)) :=
    (continuous_scalarRadicalPattern _ _).measurable
  have ha : Measurable (B.leviEmbedding F) := (B.leviEmbeddingContinuous F).continuous.measurable
  have hX := eq_map_coordinatePoint hκ hbX ha (μK := compactHaar N)
    (μX := Measure.pi fun _ : A'.RadicalPatternEntries (fun _ => True) => μ)
    (μZ := Measure.pi fun i => borelHaar μT μ (B.size i)) (c : ℝ≥0∞) hQ
  have hY := eq_map_coordinatePoint hκ hbY ha (μK := compactHaar N)
    (μX := Measure.pi fun _ : B.RadicalPatternEntries (fun _ => True) => μ)
    (μZ := Measure.pi fun i => borelHaar μT μ (B.size i)) (c : ℝ≥0∞) (hP B)
  have hβ' : ∀ g, ∫⁻ z, (((fun _ : B.Levi F => (1 : ℝ≥0)) z : ℝ≥0) : ℝ≥0∞) *
      (β (B.leviEmbedding F z * g) : ℝ≥0∞) ∂(Measure.pi fun i => borelHaar μT μ (B.size i)) = 1 := by
    intro g
    simpa only [ENNReal.coe_one, one_mul] using hβ g
  have hc0 : (c : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hc1 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  have hintX := hint.smul_measure hc0
  obtain ⟨hint', heq⟩ := integral_exchange hbY hκ hbX ha hX hY measurable_const hβc.measurable hβ'
    hΘm (fun z g => by rw [hΘ]; simp) hintX
  refine ⟨(integrable_smul_measure hc1 hc0).1 hint', ?_⟩
  rw [integral_smul_measure, integral_smul_measure] at heq
  have hne : ((c : ℝ≥0∞).toReal) ≠ 0 := by
    rw [ENNReal.coe_toReal]
    exact_mod_cast hc.ne'
  exact smul_right_injective ℂ hne heq

end Langlands.NormalizedIntertwining.Archimedean
