import Langlands.BaseChange.CuspFormOrbitalVanishing
import Langlands.Representation.NormalizedIntertwining.Archimedean.ParabolicIwasawa
import Langlands.Representation.Archimedean.TransposeHaar
import Langlands.Analysis.Local.QuotientNormalizingFunction
import Langlands.Group.GL.ParabolicQuotient

/-! # A normalizing function for the block Levi subgroup -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear MeasureTheory MeasureTheory.Measure BlockShape
open Langlands.Archimedean
open scoped ENNReal NNReal

variable {F : Type} [RCLike F]

local instance glBorelLevi {n : ℕ} : MeasurableSpace (Langlands.GeneralLinear n F) := borel _
local instance glBorelSpaceLevi {n : ℕ} : BorelSpace (Langlands.GeneralLinear n F) := ⟨rfl⟩
local instance unitsBorelLevi : MeasurableSpace (Fˣ) := borel _
local instance unitsBorelSpaceLevi : BorelSpace (Fˣ) := ⟨rfl⟩
local instance unitsSecondCountableLevi : SecondCountableTopology (Fˣ) :=
  (show Topology.IsEmbedding (Units.val : Fˣ → F) from
    Units.isEmbedding_val₀).isInducing.secondCountableTopology
local instance matrixSecondCountableLevi {n : ℕ} :
    SecondCountableTopology (Matrix (Fin n) (Fin n) F) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → F))
local instance matrixLocallyCompactLevi {n : ℕ} :
    LocallyCompactSpace (Matrix (Fin n) (Fin n) F) :=
  inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → F))
local instance glSecondCountableLevi {n : ℕ} :
    SecondCountableTopology (Langlands.GeneralLinear n F) :=
  (RankinSelberg.isOpenEmbedding_generalLinear_val (K := F) n).isInducing.secondCountableTopology
local instance glLocallyCompactLevi {n : ℕ} : LocallyCompactSpace (Langlands.GeneralLinear n F) :=
  (RankinSelberg.isOpenEmbedding_generalLinear_val (K := F) n).locallyCompactSpace
local instance subgroupBorelLevi {n : ℕ} (H : Subgroup (Langlands.GeneralLinear n F)) :
    MeasurableSpace H := borel _
local instance subgroupBorelSpaceLevi {n : ℕ} (H : Subgroup (Langlands.GeneralLinear n F)) :
    BorelSpace H := ⟨rfl⟩

variable [MeasurableSpace F] [BorelSpace F]

instance borelHaar_regular (μT : Measure Fˣ) [μT.IsHaarMeasure] [SigmaFinite μT] (μ : Measure F)
    [μ.IsAddHaarMeasure] (n : ℕ) : (borelHaar μT μ n).Regular := by
  infer_instance

instance borelHaar_isMulRightInvariant (μT : Measure Fˣ) [μT.IsHaarMeasure] [SigmaFinite μT]
    (μ : Measure F) [μ.IsAddHaarMeasure] (n : ℕ) : (borelHaar μT μ n).IsMulRightInvariant :=
  isMulRightInvariant_archimedeanGL F n _

variable {N : ℕ}

/-- **A normalizing function for the block Levi subgroup.** There is a continuous `β ≥ 0` on
`GL_N(F)` with `∫_M β(m g) dm = 1` for every `g`, for the product of the measures `borelHaar` of
the blocks. -/
theorem exists_levi_normalizer (B : BlockShape N) (μT : Measure Fˣ) [μT.IsHaarMeasure]
    [SigmaFinite μT] (μ : Measure F) [μ.IsAddHaarMeasure] :
    ∃ β : Langlands.GeneralLinear N F → ℝ≥0, Continuous β ∧
      ∀ g, ∫⁻ m, (β (B.leviEmbedding F m * g) : ℝ≥0∞)
        ∂(Measure.pi fun i => borelHaar μT μ (B.size i)) = 1 := by
  let e := B.leviEquivContinuous F
  have hem : Measurable e := (map_continuous e).measurable
  have hνH : (Measure.pi fun i => borelHaar μT μ (B.size i)).IsHaarMeasure :=
    Measure.pi.isHaarMeasure _
  have hνR : (Measure.pi fun i => borelHaar μT μ (B.size i)).IsMulRightInvariant :=
    Measure.pi.isMulRightInvariant _
  let μH : Measure (B.leviSubgroup F) := (Measure.pi fun i => borelHaar μT μ (B.size i)).map e
  have : μH.IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map _ e
  have : μH.IsMulRightInvariant := Langlands.BaseChange.isMulRightInvariant_map_continuousMulEquiv e _
  obtain ⟨ρ, hρc, hρ, -⟩ := QuotientIntegration.exists_continuous_isNormalizingFunction
    (B.leviSubgroup F) (B.isClosed_leviSubgroup F) μH
  refine ⟨ρ, hρc, fun g => ?_⟩
  have h := hρ.lintegral_eq_one g
  have hm : Measurable fun h : B.leviSubgroup F => (ρ (h.val * g) : ℝ≥0∞) :=
    (ENNReal.continuous_coe.comp (hρc.comp (continuous_subtype_val.mul continuous_const))).measurable
  rw [lintegral_map hm hem] at h
  exact h

end Langlands.NormalizedIntertwining.Archimedean
