import Langlands.Representation.RealReductive.BasicImaginaryTemperedReductionStatement
import Langlands.Representation.RealReductive.GlobalCharacterProof
import Langlands.Representation.RealReductive.InnerTypeConnectedProof
import Langlands.Representation.RealReductive.HilbertRepresentationIsometry
import Langlands.Representation.RealReductive.HilbertRepresentationTwist
import Langlands.Representation.RealReductive.OrthogonalSumTrace
import Langlands.Representation.RealReductive.InducedRepresentationTwist
import Langlands.Representation.RealReductive.ZeroGroupHaar
import Langlands.Representation.RealReductive.InductionRepresentation
import Langlands.Representation.RealReductive.CartanDecomposition

/-! # Proof of the reduction for basic representations with imaginary exponent

This module proves `BasicImaginaryTemperedReductionStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean MeasureTheory
open scoped _root_.InnerProductSpace

universe u v w

section Traces

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Global traces for a Haar measure on `⊤`.** For an admissible representation of a group
of inner type with a uniform bound on `K`-type multiplicities, every smooth compactly supported
function has a trace on `⊤` for every Haar measure of `⊤`. -/
theorem exists_hasTraceOn_top (R : RealReductiveGroup 𝔸 G) (hR : R.IsInnerType)
    (π : HilbertRepresentation.{v, w} G) (C : ℝ)
    (hadm : Langlands.Archimedean.IsAdmissible π.action R.maximalCompact)
    (hC : HasKTypeMultiplicityBound R π C)
    [mT : MeasurableSpace (⊤ : Subgroup G)] [hT : BorelSpace (⊤ : Subgroup G)]
    (μ : Measure (⊤ : Subgroup G)) (hμ : μ.IsHaarMeasure) (f : G → ℂ)
    (hf : f ∈ GlobalTestFunction R) :
    ∃ c, HasTraceOn π.action ⊤ μ f c := by
  let mG : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have hsub : @BorelSpace (⊤ : Subgroup G) _ Subtype.instMeasurableSpace :=
    Subtype.borelSpace _
  have heq : mT = Subtype.instMeasurableSpace :=
    hT.measurable_eq.trans hsub.measurable_eq.symm
  subst heq
  let mZ : MeasurableSpace R.zeroGroup := borel _
  have : BorelSpace R.zeroGroup := ⟨rfl⟩
  have := R.locallyCompactSpace_zeroGroup
  have hemb : MeasurableEmbedding (Subtype.val : (⊤ : Subgroup G) → G) :=
    MeasurableEmbedding.subtype_coe (s := ((⊤ : Subgroup G) : Set G)) (by simp)
  have : (Measure.map (Subtype.val : (⊤ : Subgroup G) → G) μ).IsHaarMeasure :=
    (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).isHaarMeasure_map μ continuous_subtype_val
      (continuous_id.subtype_mk _)
  have h := globalCharacter 𝔸 G R hR π C hadm hC
    (Measure.map (Subtype.val : (⊤ : Subgroup G) → G) μ) (Measure.haar : Measure R.zeroGroup)
  have ht := h.1.2.1 ⟨f, hf⟩
  rw [HasGlobalTrace, hemb.comap_map] at ht
  exact ⟨_, ht⟩

/-- **Traces of test functions on `⁰G`.** For an admissible representation of a group of inner
type with a uniform bound on `K`-type multiplicities, every test function has a trace on `⁰G`
for every Haar measure of `⁰G`. -/
theorem exists_hasTraceOn_zeroGroup (R : RealReductiveGroup 𝔸 G) (hR : R.IsInnerType)
    (π : HilbertRepresentation.{v, w} G) (C : ℝ)
    (hadm : Langlands.Archimedean.IsAdmissible π.action R.maximalCompact)
    (hC : HasKTypeMultiplicityBound R π C)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) (hμ : μ.IsHaarMeasure) {χ : R.splitComponent →* ℂˣ}
    (f : TestFunction R χ) :
    ∃ c, HasTraceOn π.action R.zeroGroup μ f c := by
  let mG : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have := R.locallyCompactSpace
  have h := globalCharacter 𝔸 G R hR π C hadm hC (Measure.haar : Measure G) μ
  exact ⟨_, (hasTraceOn_iff_integratedOperator π μ f _).mpr ⟨(h.2 χ f).1, rfl⟩⟩

end Traces

/-- **The reduction for basic representations with imaginary exponent.** Unitarity, induction
in stages and the uniform `K`-type bound for normalized induction, the finite orthogonal
tempered decomposition of unitary induction from tempered data, and temperedness of unitary
nondegenerate limits of discrete series give `BasicImaginaryTemperedStatement` for every
linear real reductive group. -/
theorem basicImaginaryTemperedReduction :
    BasicImaginaryTemperedReductionStatement.{u, v, w} := by
  intro h52 h54 hlim 𝔸 _ _ _ _ _ G _ _ _ R mT hT mZ hZ hconn P δ ν hbasic hν π
  have hR : R.IsInnerType := connectedRealPointsInnerType 𝔸 G R hconn
  -- the positive character `c` with `c(exp X) = e^{Re ν(X)}`
  let l : Module.Dual ℝ P.splitPart := Complex.reLm.comp (ν : P.splitPart →ₗ[ℝ] ℂ)
  obtain ⟨c, hc, hpos, hcexp⟩ := P.exists_positiveCharacter hR l fun H hH => hν H hH
  have hc1 (g : R.zeroGroup) : c g.val = 1 :=
    RealReductiveGroup.character_eq_one_of_mem_zeroGroup hc hpos g.2
  -- the imaginary part `η` of `ν`
  let η : P.ComplexDual :=
    (Complex.I • (Complex.ofRealCLM.toLinearMap.comp
      (Complex.imLm.comp (ν : P.splitPart →ₗ[ℝ] ℂ))) : P.splitPart →ₗ[ℝ] ℂ)
  have hη (H : P.splitPart) : η H = Complex.ofReal (ν H).im * Complex.I := by
    change Complex.I * ((ν H).im : ℂ) = _
    exact mul_comm _ _
  have hηre (H : P.splitPart) : (η H).re = 0 := by
    rw [hη]
    simp
  have hνη (X : P.splitPart) :
      ((c (R.exp ⟨X, P.splitPart_le X.2⟩) : ℝ) : ℂ) = Complex.exp (ν X - η X) := by
    rw [hcexp X, hη X, Complex.ofReal_exp]
    congr 1
    change ((ν X).re : ℂ) = _
    apply Complex.ext <;> simp
  have hbasicη : P.IsBasicData δ η := hbasic
  have hδu : δ.IsUnitary := hbasic.isUnitary
  have hδirr : δ.IsIrreducible := hbasic.isIrreducible
  have hπ₀u : (P.normalizedInduction δ η).IsUnitary := (h52 𝔸 G R P hR).1 δ η hδu hηre
  obtain ⟨e, he⟩ := P.exists_normalizedInduction_twist_equiv (σ := δ) hc hpos hνη
  have hπU : IsUnitaryOnZeroGroup R π := by
    intro g x y
    rw [← e.inner_map_map, he, he, hc1 g, Units.val_one, Complex.ofReal_one, one_smul,
      one_smul, hπ₀u, e.inner_map_map]
  refine ⟨⟨η, c, hbasicη, hη, hπ₀u, hc, hpos, hc1, e, he⟩, hπU, ?_⟩
  -- the tempered decomposition of `π_{δ,η}`
  have hδtemp : ∃ (_ : MeasurableSpace P.zeroLevi.zeroGroup) (_ : BorelSpace P.zeroLevi.zeroGroup)
      (μM : Measure P.zeroLevi.zeroGroup), μM.IsHaarMeasure ∧ IsTempered P.zeroLevi δ μM := by
    rcases hbasic.2 with hds | ⟨hnl, hu⟩
    · obtain ⟨-, -, m, hm, μM, hμM, hD⟩ := hds
      exact ⟨m, hm, μM, hμM, isTempered_of_isDiscreteSeries hD⟩
    · let mZL : MeasurableSpace P.zeroLevi.zeroGroup := borel _
      have : BorelSpace P.zeroLevi.zeroGroup := ⟨rfl⟩
      have := P.zeroLevi.locallyCompactSpace_zeroGroup
      exact ⟨_, inferInstance, Measure.haar, inferInstance,
        hlim 𝔸 P.zeroLeviSubgroup P.zeroLevi Measure.haar δ hnl hu⟩
  obtain ⟨mM, hmM, μM, hμM, hδT⟩ := hδtemp
  have := R.locallyCompactSpace_zeroGroup
  obtain ⟨n, summand, ι, ω, _χ, hι, horth, htop, hωπ₀, -, hsum⟩ :=
    h54 𝔸 G R P μM (Measure.haar : Measure R.zeroGroup) δ η hconn hδirr hδT hηre
  let σ : Fin n → HilbertRepresentation.{v, max v w} G := fun i => (summand i).twist c hc
  let eσ : ∀ i, (σ i).Space →ₗᵢ[ℂ] π.Space := fun i => e.symm.toLinearIsometry.comp (ι i)
  have heσ (i : Fin n) (g : G) (x : (σ i).Space) : eσ i ((σ i).action g x) = π.action g (eσ i x) :=
    HilbertRepresentation.twist_intertwining_of_equiv π hc e he (ι i) (hι i) g x
  have horthσ : ∀ i j, i ≠ j → ∀ (x : (σ i).Space) (y : (σ j).Space), ⟪eσ i x, eσ j y⟫_ℂ = 0 :=
    HilbertRepresentation.orthogonal_comp_equiv π e.symm ι horth
  have htopσ : (⨆ i, LinearMap.range (eσ i).toLinearMap) = ⊤ :=
    HilbertRepresentation.iSup_range_comp_equiv π e.symm ι htop
  obtain ⟨C, hCν⟩ := (h52 𝔸 G R P hR).2.2 δ hδu hδirr
  obtain ⟨hadm, hbound⟩ := hCν ν
  refine ⟨HilbertRepresentation.centerCharacter c * ω, n, σ, eσ,
    HilbertRepresentation.hasCentralCharacter_of_equiv (π := π) (R := R) e he hωπ₀,
    fun i => ⟨(HilbertRepresentation.isIrreducible_twist (summand i) c hc).mpr (hsum i).1,
      ⟨Measure.haar, inferInstance,
        HilbertRepresentation.isTempered_twist (summand i) hc R hc1 (hsum i).2.1⟩,
      HilbertRepresentation.hasCentralCharacter_twist (summand i) c hc R (hsum i).2.2.1,
      heσ i⟩,
    horthσ, htopσ, ?_, ?_⟩
  · intro μ hμ f hsm hcs
    obtain ⟨t, ht⟩ := exists_hasTraceOn_top R hR π C hadm hbound μ hμ f ⟨hsm, hcs⟩
    obtain ⟨ti, hti, hsum⟩ := hasTraceOn_orthogonalSum π σ eσ heσ horthσ htopσ ⊤ μ f ht
    exact ⟨ti, hti, hsum ▸ ht⟩
  · intro χ μ hμ f
    obtain ⟨t, ht⟩ := exists_hasTraceOn_zeroGroup R hR π C hadm hbound μ hμ f
    obtain ⟨ti, hti, hsum⟩ := hasTraceOn_orthogonalSum π σ eσ heσ horthσ htopσ R.zeroGroup μ f ht
    exact ⟨ti, hti, hsum ▸ ht⟩

end Langlands.RealReductive
