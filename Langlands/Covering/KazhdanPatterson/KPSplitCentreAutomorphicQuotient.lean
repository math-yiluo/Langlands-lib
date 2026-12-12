import Langlands.Covering.KazhdanPatterson.KPSplitCentreRationalGeometry
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.QuotientInvariantComparison
import Langlands.Analysis.NormalizedL2Pullback
import Langlands.TraceFormula.QuotientRightRegular

/-! # The automorphic quotient as a discrete quotient of the covering group modulo scalars -/

noncomputable section

open Filter Function MeasureTheory NumberField Set Topology
open scoped NNReal

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.NormalizedL2Pullback
attribute [local instance] trivialCoefficientAction
set_option autoImplicit false

section Comparison

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  (Γ : Subgroup H) [DiscreteTopology Γ] [MeasurableSpace (LeftQuotient Γ)]
  [BorelSpace (LeftQuotient Γ)]

private theorem compatible_measure_comparison (μ : Measure H) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] (ν : Measure (LeftQuotient Γ)) [IsFiniteMeasure ν] (hn : ν ≠ 0)
    (hi : ∀ g, MeasurePreserving (rightTranslate Γ g) ν ν) :
    ∃ (ρ : Measure (LeftQuotient Γ)) (_ : IsCompatible Γ μ Measure.count ρ)
      (c : ℝ≥0), c ≠ 0 ∧ ν = c • ρ := by
  have hΓ : IsClosed (Γ : Set H) := Subgroup.isClosed_of_discreteTopology
  let := leftQuotient_t2Space Γ hΓ
  let := leftQuotient_locallyCompactSpace Γ
  let := (leftQuotient_isOpenQuotientMap Γ).secondCountableTopology
  let : SecondCountableTopology Γ := TopologicalSpace.Subtype.secondCountableTopology (Γ : Set H)
  let : (Measure.count : Measure Γ).IsHaarMeasure :=
    { lt_top_of_isCompact := fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete
      toIsMulLeftInvariant := inferInstance
      open_pos := fun _ _ hU => Measure.count_ne_zero hU }
  obtain ⟨ρ, hρ⟩ := compatibleMeasureExists Γ hΓ μ Measure.count
  let := hρ.regular
  obtain ⟨c, hc, heq⟩ := exists_pos_smul_eq_of_rightInvariant_quotient Γ hΓ Measure.count
    ν ρ hn hρ.nonzero hi hρ.right_invariant
  exact ⟨ρ, hρ, c.toNNReal, (Real.toNNReal_pos.mpr hc).ne', heq⟩

end Comparison

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (σ : RationalGL K r →* D.cocycle.Extension)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))

local notation "G" => (D.cocycle.Extension ⧸ kpSplitCentreLift D)
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "Δ" => kpAutomorphicSubgroup D σ

include hOpen in
/-- Quotienting by the lifted positive scalars and then by the image of the rational
points gives the same space as quotienting by their product. -/
def kpSplitCentreAutomorphicHomeomorph :
    letI := D.adelicTopology
    KPAutomorphicQuotient D σ ≃ₜ LeftQuotient Γ := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  have hpre : (Γ).comap q = Δ := by
    rw [kpSplitCentreRationalSubgroup, Subgroup.comap_map_eq, QuotientGroup.ker_mk',
      sup_comm, kpAutomorphicSubgroup]
  have he (x y : D.cocycle.Extension) :
      LeftCosetSpace.mk Γ (q x) = LeftCosetSpace.mk Γ (q y) ↔ y * x⁻¹ ∈ Δ := by
    rw [LeftCosetSpace.mk_eq_mk_iff, ← hpre, Subgroup.mem_comap, map_mul, map_inv]
  let f : KPAutomorphicQuotient D σ → LeftQuotient Γ := Quotient.lift
    (fun x => LeftCosetSpace.mk Γ (q x)) (fun x y h => (he x y).mpr (QuotientGroup.rightRel_apply.mp h))
  have hf : IsQuotientMap f := IsQuotientMap.of_comp_isQuotientMap
    (LeftCosetSpace.isQuotientMap_mk Δ)
    ((LeftCosetSpace.isQuotientMap_mk Γ).comp (QuotientGroup.isQuotientMap_mk (kpSplitCentreLift D)))
  have hfi : Injective f := by
    intro a b
    obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective Δ a
    obtain ⟨y, rfl⟩ := LeftCosetSpace.mk_surjective Δ b
    exact fun h => (LeftCosetSpace.mk_eq_mk_iff Δ x y).mpr ((he x y).mp h)
  exact (isHomeomorph_iff_isQuotientMap_injective.mpr ⟨hf, hfi⟩).homeomorph f

include hOpen in
set_option maxHeartbeats 800000 in
/-- A nonzero finite invariant measure gives the same right regular representation, up to
unitary equivalence, as the quotient measure compatible with any two-sided Haar measure. -/
theorem exists_kpSplitCentreQuotient_intertwiner
    (ν : Measure (KPAutomorphicQuotient D σ)) (hν : IsKPQuotientRightInvariant D σ ν)
    (hn : ν ≠ 0) [IsFiniteMeasure ν] :
    letI := D.adelicTopology
    letI := D.adelic_isTopologicalGroup hOpen
    ∀ [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
      [DiscreteTopology Γ] [MeasurableSpace G] [BorelSpace G]
      [MeasurableSpace (LeftQuotient Γ)] [BorelSpace (LeftQuotient Γ)]
      (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant],
    ∃ (ρ : Measure (LeftQuotient Γ)) (hρ : IsCompatible Γ μ Measure.count ρ)
      (U : Lp ℂ 2 ρ ≃ₗᵢ[ℂ] Lp ℂ 2 ν), ∀ g φ,
      U (quotientRightRegular Γ ρ hρ.right_invariant g φ) = kpSplitCentreQuotientAction D ν hν g (U φ) := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  intro _ _ _ _ _ _ _ _ μ _ _
  let : BorelSpace (KPAutomorphicQuotient D σ) := ⟨rfl⟩
  let e := (kpSplitCentreAutomorphicHomeomorph D σ hOpen).toMeasurableEquiv
  have he (x : D.cocycle.Extension) (a : KPAutomorphicQuotient D σ) :
      rightTranslate Γ (q x) (e a) = e (LeftCosetSpace.rightTranslate Δ x a) := by
    obtain ⟨y, rfl⟩ := LeftCosetSpace.mk_surjective Δ a
    change LeftCosetSpace.mk Γ (q y * q x) = LeftCosetSpace.mk Γ (q (y * x))
    rw [map_mul]
  have hi (g : G) : MeasurePreserving (rightTranslate Γ g) (ν.map e) (ν.map e) := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (kpSplitCentreLift D) g
    refine ⟨(rightTranslate Γ (q x)).measurable, ?_⟩
    rw [Measure.map_map (rightTranslate Γ (q x)).measurable e.measurable,
      show rightTranslate Γ (q x) ∘ e = e ∘ LeftCosetSpace.rightTranslate Δ x from funext (he x),
      ← Measure.map_map e.measurable (hν x).measurable, (hν x).map_eq]
  obtain ⟨ρ, hρ, c, hc, hm⟩ := compatible_measure_comparison Γ μ (ν.map e)
    ((Measure.map_eq_zero_iff e.measurable.aemeasurable).not.mpr hn) hi
  let U := isometryEquiv e c hc hm
  refine ⟨ρ, hρ, U, ?_⟩
  intro g φ
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (kpSplitCentreLift D) g
  let π := quotientRightRegular Γ ρ hρ.right_invariant
  change U (π (q x) φ) = Lp.compMeasurePreserving _ (hν x) (U φ)
  apply Lp.ext
  filter_upwards [coeFn_isometryEquiv e c hc hm (π (q x) φ),
    QuasiMeasurePreserving.ae_eq_comp (quasiMeasurePreserving e c hm)
      (quotientRightRegular_coeFn Γ ρ hρ.right_invariant (q x) φ),
    Lp.coeFn_compMeasurePreserving (U φ) (hν x),
    (hν x).quasiMeasurePreserving.ae_eq_comp (coeFn_isometryEquiv e c hc hm φ)] with a h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₂ h₃ h₄
  dsimp only [U, π] at *
  rw [h₁, h₂, h₃, h₄, he]

end Langlands.KazhdanPatterson
