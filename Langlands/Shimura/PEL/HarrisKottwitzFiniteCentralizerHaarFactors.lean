import Langlands.Analysis.Local.HaarProductFactors
import Langlands.Shimura.PEL.HarrisKottwitzRegularPointCount
import Langlands.Shimura.Unitary.KottwitzSplitChartTangentHaar

/-! # The factors of the finite centralizer Haar measure -/

open MeasureTheory NumberField Topology
open Langlands.Global Langlands.QuotientIntegration
open Langlands.Shimura.KottwitzGlobal Langlands.Shimura.KottwitzLocal
open Langlands.Shimura.KottwitzUnramified

set_option autoImplicit false

namespace Langlands.Shimura.PEL.KottwitzPointCount

attribute [local instance] finiteAdelicMeasurableSpace finiteAdelicBorelSpace
  localPointsMeasurableSpace localPointsBorelSpace primeToPointsMeasurableSpace
  primeToPointsBorelSpace

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
  {τ : AlgebraInvolution ℚ A} {p : ℕ} [Fact p.Prime]

/-- The two measures of a finite centralizer Haar are Haar and sigma-finite. -/
abbrev FiniteCentralizerHaarFactorsStatement (μ : FiniteCentralizerHaar τ p) : Prop :=
  μ.atP.IsHaarMeasure ∧ μ.away.IsHaarMeasure ∧ SigmaFinite μ.atP ∧ SigmaFinite μ.away

theorem FiniteCentralizerHaar.haarFactors (μ : FiniteCentralizerHaar τ p) :
    FiniteCentralizerHaarFactorsStatement μ := by
  let e := localSplit p τ
  let : SecondCountableTopology (FiniteAdeles ℚ) := finiteAdeles_secondCountableTopology ℚ
  let : SecondCountableTopology τ.FiniteAdelicPoints :=
    points_secondCountableTopology τ (FiniteAdeles ℚ)
  let : SecondCountableTopology (τ.Points (BaseField p)) :=
    (e.symm.toHomeomorph.isEmbedding.comp
      (isEmbedding_prodMkLeft (1 : τ.PrimeToPoints p))).secondCountableTopology
  let : SecondCountableTopology (τ.PrimeToPoints p) :=
    (e.symm.toHomeomorph.isEmbedding.comp
      (isEmbedding_prodMkRight (1 : τ.Points (BaseField p)))).secondCountableTopology
  let : LocallyCompactSpace (τ.Points (BaseField p) × τ.PrimeToPoints p) :=
    e.toHomeomorph.locallyCompactSpace_iff.mp inferInstance
  let : LocallyCompactSpace (τ.Points (BaseField p)) :=
    (isOpenQuotientMap_fst (Y := τ.PrimeToPoints p)).locallyCompactSpace
  let : LocallyCompactSpace (τ.PrimeToPoints p) :=
    (isOpenQuotientMap_snd (X := τ.Points (BaseField p))).locallyCompactSpace
  let : μ.product.IsHaarMeasure := μ.haar
  have hmap : μ.product.map e = μ.atP.prod μ.away := by
    have he : Measurable (e : _ → _) := e.continuous.measurable
    have hei : Measurable (e.symm : _ → _) := e.symm.continuous.measurable
    change ((μ.atP.prod μ.away).map e.symm).map e = μ.atP.prod μ.away
    rw [Measure.map_map he hei,
      show (e : _ → _) ∘ e.symm = id from funext e.apply_symm_apply, Measure.map_id]
  obtain ⟨hp, haway⟩ := haarProductFactors μ.atP μ.away
    (hmap ▸ e.isHaarMeasure_map μ.product)
  let : μ.atP.IsHaarMeasure := hp
  let : μ.away.IsHaarMeasure := haway
  exact ⟨hp, haway, sigmaFinite_of_locallyFinite, sigmaFinite_of_locallyFinite⟩

end Langlands.Shimura.PEL.KottwitzPointCount
