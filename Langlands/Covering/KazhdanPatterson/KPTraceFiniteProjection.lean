import Langlands.Covering.KazhdanPatterson.KPTraceTensorMatch
import Langlands.Covering.KazhdanPatterson.ContinuousUnipotentSplittings
import Langlands.HarmonicAnalysis.Distribution.AntiGenuineProjection

/-! # Anti-genuine finite factors of the trace comparison -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory HarmonicAnalysis HarmonicAnalysis.Distribution _root_.Topology
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
attribute [local instance] trivialCoefficientAction

section Projection
variable {A E : Type*} [CommGroup A] [Fintype A] [Group E]
  [TopologicalSpace E] [IsTopologicalGroup E] (ι : A →* E) (ε : A →* ℂˣ)

/-- The factor on the twisted cover before its central measure is adjusted. -/
def kpTraceProjectedFactor (u : SchwartzBruhat E) : SchwartzBruhat E :=
  antiGenuineProjection ι ε u

theorem kpTraceProjectedFactor_support (u : SchwartzBruhat E) (x : E)
    (h : kpTraceProjectedFactor ι ε u x ≠ 0) : ∃ a, u (ι a * x) ≠ 0 := by
  by_contra! hz
  exact h (by simp [kpTraceProjectedFactor, antiGenuineProjection_apply, hz])

private theorem integral_projected_factor {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [T2Space E] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (u : SchwartzBruhat E) (i : X → E) (hi : IsClosedEmbedding i) (w : X → ℂ) (hw : Continuous w)
    (c : ℂ) (h : ∀ a, (ε a : ℂ) * (∫ x, u (ι a * i x) * w x ∂μ) = c) :
    ∫ x, kpTraceProjectedFactor ι ε u (i x) * w x ∂μ = c := by
  have hint (a : A) : Integrable (fun x => (ε a : ℂ) * (u (ι a * i x) * w x)) μ := by
    have he := (Homeomorph.mulLeft (ι a)).isClosedEmbedding.comp hi
    exact (((u.continuous.comp he.continuous).mul hw).integrable_of_hasCompactSupport
      (μ := μ) (u.hasCompactSupport.comp_isClosedEmbedding he).mul_right).const_mul _
  simp only [kpTraceProjectedFactor, antiGenuineProjection_apply, mul_assoc, Finset.sum_mul]
  rw [integral_const_mul, integral_finsetSum _ (fun a _ => hint a)]
  simp_rw [integral_const_mul, h]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀]
  exact_mod_cast Fintype.card_ne_zero

theorem kpTraceProjectedFactor_centerAverage [T2Space E]
    [MeasurableSpace (Subgroup.center E)] [BorelSpace (Subgroup.center E)]
    (μ : Measure (Subgroup.center E)) [μ.IsHaarMeasure] (ω : Subgroup.center E →* ℂˣ)
    (hω : Continuous ω) (hz : ∀ a, ι a ∈ Subgroup.center E)
    (hε : ∀ a, ω ⟨ι a,hz a⟩ = ε a) (u : SchwartzBruhat E) :
    centerAverage μ ω (kpTraceProjectedFactor ι ε u) = centerAverage μ ω u := by
  funext g
  have hc : IsClosed (Subgroup.center E : Set E) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  refine integral_projected_factor ι ε μ u (fun z => z.val * g)
    ((Homeomorph.mulRight g).isClosedEmbedding.comp hc.isClosedEmbedding_subtypeVal)
    (fun z => (ω z : ℂ)) (Units.continuous_val.comp hω) _ (fun a => ?_)
  have he (z : Subgroup.center E) : ι a * (z.val * g) = z.val * (ι a * g) := by
    rw [← mul_assoc, Subgroup.mem_center_iff.mp z.property (ι a), mul_assoc]
  simp_rw [he]
  change (ε a : ℂ) * centerAverage μ ω u ((⟨ι a,hz a⟩ : Subgroup.center E).val * g) = _
  have : μ.IsMulRightInvariant := ⟨fun t => by
    rw [show (· * t) = (t * ·) from funext fun s =>
      Subtype.ext (Subgroup.mem_center_iff.mp t.property s.val), map_mul_left_eq_self]⟩
  rw [centerAverage_mul, hε, mul_inv_cancel_left₀ (ε a).ne_zero]

end Projection

section Radical
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n r : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
local notation "p" => projection σ
local notation "E" => σ.Extension

include hn in
theorem kpTrace_closed_radical (B : GeneralLinear.BlockShape r) (N : Subgroup E)
    (hm : N.map p = B.unipotentSubgroup F) (hi : Set.InjOn p N) :
    letI := D.topology
    IsClosed (N : Set E) := by
  let := D.topology
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := D.t2Space
  let U := B.unipotentSubgroup F
  have he (x : U) : ∃ y ∈ N, p y = x.val := by
    change x.val ∈ N.map p
    rw [hm]
    exact x.property
  choose s hs hps using he
  let j : U →* E :=
    { toFun := s
      map_one' := hi (hs 1) N.one_mem (by rw [hps, map_one]; rfl)
      map_mul' := fun a b => hi (hs _) (N.mul_mem (hs a) (hs b)) (by rw [map_mul,hps,hps,hps]; rfl) }
  have hj : Continuous j := D.continuous_lift_of_powerMapOpenAtOne
    (powerMapOpenAtOne_blockUnipotent n hn B) σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property)) U.subtype continuous_subtype_val j hps
  have hcomp : IsProperMap (p ∘ j) := by
    rw [show p ∘ j = (Subtype.val : U → _) from funext hps]
    exact (B.isClosed_unipotentSubgroup F).isClosedEmbedding_subtypeVal.isProperMap
  have hr : (N : Set E) = j '' Set.univ := by
    ext x
    constructor
    · intro hx
      let a : U := ⟨p x,by unfold U; rw [← hm]; exact ⟨x,hx,rfl⟩⟩
      exact ⟨a,Set.mem_univ _,hi (hs a) hx (hps a)⟩
    · rintro ⟨a,_,rfl⟩
      exact hs a
  rw [hr]
  exact (isProperMap_of_comp_of_t2 hj D.continuous_projection hcomp).isClosedMap _ isClosed_univ

include hn in
theorem kpTraceProjectedFactor_supercusp [Fintype (rootsOfUnity n F)]
    [t : TopologicalSpace E] [T2Space E] [IsTopologicalGroup E] [MeasurableSpace E] [BorelSpace E]
    (ht : D.topology = t) (ε : rootsOfUnity n F →* ℂˣ) (u : SchwartzBruhat E)
    (hu : IsCoverSupercuspForm σ u) :
    IsCoverSupercuspForm σ (kpTraceProjectedFactor (inl σ) ε u) := by
  intro B hB N hm hi μ hμ x y
  have hc : IsClosed (N : Set E) := by
    have h := kpTrace_closed_radical σ D hn B N hm hi
    rw [ht] at h
    exact h
  have he : IsClosedEmbedding (fun z : N => x * z.val * y) :=
    (Homeomorph.mulRight y).isClosedEmbedding.comp
      ((Homeomorph.mulLeft x).isClosedEmbedding.comp hc.isClosedEmbedding_subtypeVal)
  have h := integral_projected_factor (inl σ) ε μ u _ he (fun _ => 1) continuous_const 0 (by
    intro a
    simp only [mul_one, ← mul_assoc, hu B hB N hm hi μ hμ, mul_zero])
  simpa only [mul_one] using h

end Radical
end Langlands.KazhdanPatterson
