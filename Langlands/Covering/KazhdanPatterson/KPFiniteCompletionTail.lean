import Langlands.TraceFormula.CyclicInductionInertSphericalTensorMatching
import Langlands.Covering.KazhdanPatterson.KPFinitePowerTail
import Langlands.Covering.KazhdanPatterson.KPRankOneCocycle
import Langlands.Global.Factors.HeckeEulerProduct
import Langlands.LocalField.PadicResidueNormalization

/-! # The finite Euler tail in a number-field completion -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter IsDedekindDomain MeasureTheory
open Langlands.Global
open NumberField hiding FinitePlace
open Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic
open GeneralLinear.Iwasawa (IsUniformizingElement)
open scoped _root_.Topology Valued WithZero

universe u

variable {K : Type u} [Field K] [NumberField K] (v : Langlands.Global.FinitePlace K)

set_option hygiene false in local notation "F" => FiniteCompletion K v

private local instance : ValuativeRel F := (topologicalData v).valuativeRel
private local instance : IsNonarchimedeanLocalField F := (topologicalData v).localField

/-- The residue-normalized absolute value in the completion is its adelic norm. -/
theorem kpFiniteCompletion_residueAbs_eq_norm (x : F) :
    LocalField.residueNormalizedAbsoluteValue F x = ‖x‖ :=
  (congrFun (Langlands.TraceFormula.cyclicInductionPlaceAbs_finite_eq_residueNormalizedAbsoluteValue v) x).symm

theorem kpFiniteCompletion_uniformizerNorm {ϖ : Fˣ}
    (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ) :
    ‖(ϖ : F)‖ = (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by
  have hq : LocalField.residueCardinality F = (topologicalData v).residueCardinality :=
    (topologicalData v).general_residueCardinality_eq
  rw [← kpFiniteCompletion_residueAbs_eq_norm, residueAbs_uniformizer_eq_inv_card hϖ, hq,
    HeckeEulerProduct.residueCardinality_eq]

private theorem kpFiniteCompletion_ringOfIntegers :
    (FML.ringOfIntegers F : Set F) = v.adicCompletionIntegers K := by
  ext x
  change x ∈ (topologicalData v).Integers ↔ x ∈ v.adicCompletionIntegers K
  rw [HeckeEulerProduct.mem_integers_iff,
    IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers,
    Valued.toNormedField.norm_le_one_iff]

variable [MeasurableSpace F] [BorelSpace F]

/-- In a finite completion the limit of the inverse Euler tail on each neighborhood
of zero is the degree's adelic absolute value divided by the degree. -/
def KPFiniteCompletionTailStatement
    {K : Type u} [Field K] [NumberField K] (v : Langlands.Global.FinitePlace K) [MeasurableSpace F]
    [BorelSpace F] : Prop :=
  ∀ (n : ℕ) [NeZero n], (primitiveRoots n K).Nonempty →
    ∀ {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ) (ξ : Fˣ)
      (μ : Measure F) [μ.IsAddHaarMeasure],
    μ (v.adicCompletionIntegers K : Set F) = 1 →
    ∀ {U : Set F}, IsOpen U → 0 ∈ U →
      Tendsto (fun u => (kpFiniteEulerTailMeasure hϖ μ n ξ u).real U)
        (𝓝[>] (0 : ℝ)) (𝓝 (HeightOneSpectrum.adicAbv K v (n : K) / (n : ℝ)))

theorem tendsto_kpFiniteCompletionEulerTail : KPFiniteCompletionTailStatement v := by
  intro n hn hζ ϖ hϖ ξ μ hμ hvol U hU h0
  have hnF : (n : F) ≠ 0 := by
    rw [← map_natCast (NumberField.FinitePlace.embedding v)]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (NeZero.ne n))
  obtain ⟨ζ, hζ⟩ := hζ
  have hroot := ((mem_primitiveRoots (Nat.pos_of_ne_zero (NeZero.ne n))).mp hζ).map_of_injective
    (NumberField.FinitePlace.embedding v).injective
  have hmass : μ.real (FML.ringOfIntegers F : Set F) = 1 := by
    rw [measureReal_def, kpFiniteCompletion_ringOfIntegers, hvol, ENNReal.toReal_one]
  have ht := tendsto_kpFiniteEulerTailMeasure hϖ μ ξ hnF hroot.card_rootsOfUnity hmass hU h0
  rw [kpFiniteCompletion_residueAbs_eq_norm] at ht
  rw [← NumberField.FinitePlace.norm_embedding, map_natCast]
  exact ht

end Langlands.KazhdanPatterson
