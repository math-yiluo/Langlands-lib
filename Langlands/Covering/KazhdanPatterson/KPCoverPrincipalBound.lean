import Langlands.Covering.KazhdanPatterson.KPLinearPrincipalBound
import Langlands.Covering.KazhdanPatterson.KPGenericPrincipalBound
import Langlands.Covering.KazhdanPatterson.KPLocalSheetMeasure
import Langlands.Covering.KazhdanPatterson.KPStarCharacterDeterminationReductionProof

/-! # Principal averages of densities on a finite cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory ValuativeRel BaseChange JacquetLanglands Conductor Filter Set PrincipalLayer
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

namespace PrincipalLayer

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r : ℕ}
local notation "G" => GeneralLinear (r+1) F
local notation "K" => principalLevelOpenSubgroup F r

/-- On sufficiently deep principal subgroups inside a fixed injective open
subgroup, projection pushes the restricted Haar measure to the corresponding
restricted measure on the linear group. -/
theorem eventually_map_upstairs {E : Type} [Group E] [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace G] [BorelSpace G]
    (p : E →* G) (hp : Continuous p) (ho : IsOpenMap p)
    (ν : Measure E) (μ : Measure G) {U : Set E} (hU : IsOpen U) (hu : 1 ∈ U)
    (hvol : ∀ J ⊆ U, μ (p '' J) = ν J) (S : OpenSubgroup E) (hi : InjOn p (S : Set E)) :
    ∀ᶠ m : ℕ in atTop, (ν.restrict (upstairs p S m)).map p = μ.restrict (K m) ∧
      ν.real (upstairs p S m) = μ.real (K m) := by
  obtain ⟨j,_,hj⟩ := principalLevelCofinal F r _ ((ho _ S.isOpen).mem_nhds
    (show (1 : G) ∈ p '' (S : Set E) from ⟨1,S.one_mem,map_one _⟩))
  filter_upwards [eventually_ge_atTop j, eventually_mem p S hi ho (hU.mem_nhds hu)] with m hm hsmall
  let J := (upstairs p S m : Set E)
  have hs : J ⊆ U := fun g hg => hsmall g hg.1 hg.2
  have him : p '' J = (K m : Set G) := by
    ext x
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact hg.2
    intro hx
    obtain ⟨g,hg,rfl⟩ := hj (principalLevelSubgroup_antitone F r hm hx)
    exact ⟨g,⟨hg,hx⟩,rfl⟩
  refine ⟨?_, by rw [Measure.real, Measure.real, ← hvol J hs, him]⟩
  ext A hA
  rw [Measure.map_apply hp.measurable hA, Measure.restrict_apply (hp.measurable hA),
    Measure.restrict_apply hA, ← hvol _ (inter_subset_right.trans hs), image_preimage_inter, him]

end PrincipalLayer

/-- The expected principal growth rate for the norm integral on the cover,
with the threshold allowed to depend on the injective open subgroup. -/
def KPCoverPrincipalBoundStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (r n : ℕ) (σ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)), (n : F) ≠ 0 →
    letI := D.topology
    letI := D.isTopologicalGroup
    letI : MeasurableSpace σ.Extension := borel _
    ∀ (ν : Measure σ.Extension) [ν.IsHaarMeasure] (B : ℝ), 0 ≤ B →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : OpenSubgroup σ.Extension, InjOn (projection σ) (S : Set σ.Extension) →
    ∀ᶠ m : ℕ in atTop, ∀ θ : σ.Extension → ℂ,
      let J := upstairs (projection σ) S (m*2)
      IntegrableOn θ J ν →
      (∀ g ∈ J, IsRegularSemisimple (projection σ g) →
        ‖θ g‖ * kpWeylDiscriminantFactor (projection σ g) ≤ B) →
      (∫ g in J, ‖θ g‖ ∂ν) ≤ ν.real J * (C * (Nat.card 𝓀[F] : ℝ) ^ (m*((r+1)*r)))

theorem kpCoverPrincipalBound : KPCoverPrincipalBoundStatement := by
  intro F _ _ _ _ _ r n σ D hn
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_secondCountableTopology F (r+1)
  let : MeasurableSpace σ.Extension := borel _
  have : BorelSpace σ.Extension := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear (r+1) F) := borel _
  have : BorelSpace (GeneralLinear (r+1) F) := ⟨rfl⟩
  intro ν _ B hB
  obtain ⟨μ,hμ,hvol⟩ := kpLocalSheetMeasure D ν
  obtain ⟨U,hU,hu,_,hvol'⟩ := hvol 1
  obtain ⟨C,hC,hweyl⟩ := principalWeyl F r μ
  refine ⟨C * B, mul_nonneg hC hB, ?_⟩
  intro S hinj
  let p := projection σ
  have he := eventually_map_upstairs p D.continuous_projection D.isOpenMap_projection ν μ
    hU hu hvol' S hinj
  have ht : Tendsto (fun m : ℕ => m*2) atTop atTop :=
    tendsto_atTop_mono (fun m => show m ≤ m*2 by omega) tendsto_id
  filter_upwards [ht.eventually he, eventually_gt_atTop 0] with m heq hm θ J hi hθ
  let d := fun g : GeneralLinear (r+1) F => (kpWeylDiscriminantFactor g)⁻¹
  have hd : LocallyIntegrable d μ := generalLinearInverseDiscriminantLocalIntegrability F _ μ
  have hj : Integrable d ((ν.restrict J).map p) := by
    rw [heq.1]
    exact hd.integrableOn_isCompact (isCompact_principalLevelOpenSubgroup F r _)
  have hp := D.continuous_projection.measurable.aemeasurable (μ := ν.restrict J)
  have ho : IsOpen (J : Set σ.Extension) := upstairs_open p S D.continuous_projection _
  calc
    _ ≤ ∫ g in J, d (p g) * B ∂ν := by
      refine integral_mono_ae hi.norm ((hj.comp_aemeasurable hp).mul_const B) ?_
      filter_upwards [ae_restrict_mem ho.measurableSet,
        ae_restrict_of_ae (ae_regularSemisimple_projection σ D hn ν)] with g hg hr
      exact (le_inv_mul_iff₀ (kpWeylDiscriminantFactor_pos hr)).mpr
        ((mul_comm _ _).trans_le (hθ g hg hr))
    _ = _ := by
      rw [integral_mul_const, ← integral_map hp hj.aestronglyMeasurable, heq.1, heq.2,
        show (∫ g in principalLevelOpenSubgroup F r (m*2), d g ∂μ) = _ from hweyl m hm]
      ring

#check KPCoverPrincipalBoundStatement
end Langlands.KazhdanPatterson
