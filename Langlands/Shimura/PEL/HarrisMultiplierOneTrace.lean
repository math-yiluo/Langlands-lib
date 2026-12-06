import Langlands.Analysis.OperatorTraceOrthogonalCompression
import Langlands.Shimura.PEL.HarrisPacketSummandRestriction
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

/-! # Restriction and splitting of the Harris operator trace -/

noncomputable section

open Algebra NumberField MeasureTheory Set Topology
open Langlands.Analysis.OperatorIdeals
open scoped Classical TensorProduct InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w h h'

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "H" => ↥(multiplier σ).ker
local notation "i₁" => harrisMultiplierOneInclusion D

private local instance : MeasurableSpace (multiplier D.rationalInvolution).ker := borel _
private local instance : BorelSpace (multiplier D.rationalInvolution).ker := ⟨rfl⟩

omit [IsScalarTower E F A] in
private theorem multiplierOne_range : range (i₁) = {g : G₁ | multiplier σ g.val = 1} := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    exact x.prop
  · intro hg
    exact ⟨⟨g.val, hg⟩, Subtype.ext rfl⟩

omit [IsScalarTower E F A] in
/-- A vector-valued integrable function supported in multiplier one has the
same integral for the pullback measure on that subgroup. -/
theorem integrable_integral_multiplierOne {V : Type h'}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {μ : Measure G₁} {f : G₁ → V}
    (hf : Integrable f μ) (hzero : ∀ g : G₁, multiplier σ g.val ≠ 1 → f g = 0) :
    Integrable (fun g : H => f ((i₁) g)) (μ.comap (i₁)) ∧
      (∫ g : H, f ((i₁) g) ∂(μ.comap (i₁))) = ∫ g : G₁, f g ∂μ := by
  have ho := isOpenEmbedding_harrisMultiplierOneInclusion D
  have he := ho.measurableEmbedding
  have hind : (range (i₁)).indicator f = f := by
    funext g
    by_cases hg : g ∈ range (i₁)
    · exact indicator_of_mem hg _
    · have hν : multiplier σ g.val ≠ 1 := fun h => hg (by rwa [multiplierOne_range])
      rw [indicator_of_notMem hg, hzero g hν]
  refine ⟨?_, ?_⟩
  · apply he.integrable_map_iff.mp
    rw [he.map_comap]
    exact hf.integrableOn
  · rw [← he.integral_map, he.map_comap, ← integral_indicator ho.isOpen_range.measurableSet, hind]

variable (P : RealRepresentation.{u,v,w,h} D C)

private theorem hasTrace_multiplierOne_compression (μ : Measure G₁) (f : G → ℂ)
    (hf : ∀ g : G₁, multiplier σ g.val ≠ 1 → f g.val = 0)
    (B : P.Space →L[ℂ] P.Space)
    (hB : ∀ x : P.Space,
      Integrable (fun g : G₁ => f g.val • P.action g.val x) μ ∧
      B x = ∫ g : G₁, f g.val • P.action g.val x ∂μ)
    (S : Submodule ℂ P.Space) [CompleteSpace S]
    (hS : IsTraceClass (orthogonalCompression S B)) :
    ClozelRealPlace.HasTrace (fun g : H => orthogonalCompression S (P.action g.val))
      (μ.comap (i₁)) (fun g => f g.val) 1 (operatorTrace (orthogonalCompression S B)) := by
  refine ⟨orthogonalCompression S B, hS, rfl, fun x => ?_⟩
  change Integrable (fun g : H => f g.val • orthogonalCompression S (P.action g.val) x)
      (μ.comap (i₁)) ∧
    orthogonalCompression S B x =
      ∫ g : H, f g.val • orthogonalCompression S (P.action g.val) x ∂(μ.comap (i₁))
  have h := orthogonalCompression_apply_integral S B
    (fun g : G₁ => P.action g.val) (fun g => f g.val) hB x
  have hr := integrable_integral_multiplierOne D h.1 (fun g hg => by rw [hf g hg, zero_smul])
  exact ⟨hr.1, h.2.trans hr.2.symm⟩

/-- A trace on a test supported on the multiplier-one subgroup is the sum of its
diagonal-block traces with the restricted measure. -/
def HarrisMultiplierOneTraceSplitStatement : Prop :=
  ∀ (μ : Measure G₁) (f : G → ℂ) (z : ℂ), P.HasTrace μ f z →
    (∀ g : G₁, multiplier σ g.val ≠ 1 → f g.val = 0) →
    ∀ (S : Submodule ℂ P.Space) [CompleteSpace S],
      ∃ z₁ z₂ : ℂ, z = z₁ + z₂ ∧
        ClozelRealPlace.HasTrace (fun g : H => orthogonalCompression S (P.action g.val))
          (μ.comap (i₁)) (fun g => f g.val) 1 z₁ ∧
        ClozelRealPlace.HasTrace (fun g : H => orthogonalCompression Sᗮ (P.action g.val))
          (μ.comap (i₁)) (fun g => f g.val) 1 z₂

theorem harrisMultiplierOneTraceSplit : HarrisMultiplierOneTraceSplitStatement D C P := by
  rintro μ f z ⟨B, hB, htrace, hint⟩ hf S _
  obtain ⟨hS, hSc, hsum⟩ := operatorTrace_orthogonalCompression_add S B hB
  exact ⟨_, _, htrace.symm.trans hsum,
    hasTrace_multiplierOne_compression D C P μ f hf B hint S hS,
    hasTrace_multiplierOne_compression D C P μ f hf B hint Sᗮ hSc⟩

end Langlands.Shimura.KottwitzReal
