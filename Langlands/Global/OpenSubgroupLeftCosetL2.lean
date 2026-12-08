import Langlands.Analysis.L2MeasurableEmbeddingPullback
import Langlands.Global.OpenSubgroupLeftCosetSpace
import Langlands.TraceFormula.QuotientRightRegular

/-! # Restriction to open-subgroup orbits on a left quotient -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open MeasureTheory Set Topology Filter
open Langlands.Analysis Langlands.TraceFormula

namespace Langlands.Global.LeftCosetSpace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (Γ : Subgroup G) (U : OpenSubgroup G)
  [MeasurableSpace (LeftCosetSpace Γ)] [BorelSpace (LeftCosetSpace Γ)]
  (μ : Measure (LeftCosetSpace Γ))

local notation "Δ" => openSubgroupStabilizer Γ U
local notation "ιₓ" => openSubgroupOrbitMap Γ U
local notation "τ" => Langlands.QuotientIntegration.rightTranslate

private local instance : IsTopologicalGroup ↥U :=
  inferInstanceAs (IsTopologicalGroup U.toSubgroup)

private local instance (x : G) : MeasurableSpace (LeftCosetSpace (Δ x)) := borel _
private local instance (x : G) : BorelSpace (LeftCosetSpace (Δ x)) := ⟨rfl⟩

theorem measurableEmbedding_openSubgroupOrbitMap (x : G) :
    MeasurableEmbedding (ιₓ x) :=
  (isOpenEmbedding_openSubgroupOrbitMap Γ U x).measurableEmbedding

/-- The measure comap along the open-subgroup orbit map. With the Borel structures
of the quotient topologies, it identifies with the restriction to that orbit. -/
def openSubgroupOrbitMeasure (x : G) : Measure (LeftCosetSpace (Δ x)) :=
  μ.comap (ιₓ x)

local notation "μₓ" => openSubgroupOrbitMeasure Γ U μ
local notation "he" => measurableEmbedding_openSubgroupOrbitMap Γ U

instance openSubgroupOrbitMeasure_finite [IsFiniteMeasure μ] (x : G) :
    IsFiniteMeasure (μₓ x) := by
  constructor
  rw [openSubgroupOrbitMeasure, (he x).comap_apply]
  exact measure_lt_top _ _

instance openSubgroupOrbitMeasure_openPos [μ.IsOpenPosMeasure] (x : G) :
    (μₓ x).IsOpenPosMeasure :=
  Measure.IsOpenPosMeasure.comap μ (isOpenEmbedding_openSubgroupOrbitMap Γ U x)

omit [MeasurableSpace (LeftCosetSpace Γ)] [BorelSpace (LeftCosetSpace Γ)] in
private theorem openSubgroupOrbitMap_translate (x : G) (u : U.toSubgroup)
    (q : LeftCosetSpace (Δ x)) :
    ιₓ x (τ (Δ x) u q) = τ Γ (u : G) (ιₓ x q) :=
  openSubgroupOrbitMap_rightTranslate Γ U x u q

theorem openSubgroupOrbitMeasure_rightInvariant
    (hμ : ∀ g : G, MeasurePreserving (τ Γ g) μ μ) (x : G) (u : U.toSubgroup) :
    MeasurePreserving (τ (Δ x) u) (μₓ x) (μₓ x) := by
  let S := range (ιₓ x)
  have hpre : (τ Γ (u : G)) ⁻¹' S = S := by
    ext q
    change τ Γ (u : G) q ∈ S ↔ q ∈ S
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨τ (Δ x) u⁻¹ y, ?_⟩
      rw [openSubgroupOrbitMap_translate Γ U, hy, Langlands.QuotientIntegration.rightTranslate_mul]
      simp
    · rintro ⟨y, rfl⟩
      exact ⟨τ (Δ x) u y, openSubgroupOrbitMap_translate Γ U x u y⟩
  have hres := (hμ u).restrict_preimage (he x).measurableSet_range
  rw [hpre] at hres
  let hr := (τ (Δ x) u).continuous.measurable
  refine ⟨hr, (he x).map_injective ?_⟩
  have hm : Measure.map (ιₓ x) (μₓ x) = μ.restrict S := (he x).map_comap μ
  have hcomp : (ιₓ x) ∘ τ (Δ x) u = (τ Γ (u : G)) ∘ (ιₓ x) :=
    funext (openSubgroupOrbitMap_translate Γ U x u)
  rw [Measure.map_map (he x).measurable hr, hcomp,
    ← Measure.map_map (hμ u).measurable (he x).measurable, hm, hres.map_eq]

/-- Restriction of an ambient \(L^2\) class to an open orbit. -/
def openSubgroupOrbitPullback (x : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 (μₓ x) :=
  l2Pullback (he x) μ

local notation "R" => openSubgroupOrbitPullback Γ U μ

theorem openSubgroupOrbitPullback_rightRegular
    (hμ : ∀ g : G, MeasurePreserving (τ Γ g) μ μ)
    (x : G) (u : U.toSubgroup) (f : Lp ℂ 2 μ) :
    R x (quotientRightRegular Γ μ hμ u f) =
      quotientRightRegular (Δ x) (μₓ x)
        (openSubgroupOrbitMeasure_rightInvariant Γ U μ hμ x) u (R x f) := by
  let hμx := openSubgroupOrbitMeasure_rightInvariant Γ U μ hμ x
  apply Lp.ext
  filter_upwards [coeFn_l2Pullback (he x) μ (quotientRightRegular Γ μ hμ u f),
    (quasiMeasurePreserving_comap_of_embedding (he x) μ).ae_eq_comp
      (quotientRightRegular_coeFn Γ μ hμ u f),
    quotientRightRegular_coeFn (Δ x) (μₓ x) hμx u (R x f),
    (hμx u).quasiMeasurePreserving.ae_eq_comp (coeFn_l2Pullback (he x) μ f)]
      with q h1 h2 h3 h4
  exact h1.trans (h2.trans ((congrArg f (openSubgroupOrbitMap_translate Γ U x u q)).symm.trans
    (h4.symm.trans h3.symm)))

/-- On a compact quotient, restriction to the open orbits detects every
nonzero \(L^2\) class. -/
theorem eq_zero_of_openSubgroupOrbitPullback_eq_zero [CompactSpace (LeftCosetSpace Γ)]
    (f : Lp ℂ 2 μ) (hf : ∀ x : G, R x f = 0) : f = 0 := by
  have hcover (q : LeftCosetSpace Γ) : ∃ x : G, q ∈ range (ιₓ x) := by
    obtain ⟨x, rfl⟩ := mk_surjective Γ q
    exact ⟨x, mk (Δ x) 1, by simp⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : G => range (ιₓ x))
    (fun x => (isOpenEmbedding_openSubgroupOrbitMap Γ U x).isOpen_range)
    (fun q _ => mem_iUnion.mpr (hcover q))
  have hzero (x : G) : ∀ᵐ q ∂μ, q ∈ range (ιₓ x) → f q = 0 :=
    (ae_restrict_iff' (he x).measurableSet_range).mp
      ((l2Pullback_eq_zero_iff (he x) μ f).mp (hf x))
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [(eventually_all_finset t).mpr (fun x _ => hzero x)] with q hq
  obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.mp (ht (mem_univ q))
  exact hq x hx hqx

end Langlands.Global.LeftCosetSpace
