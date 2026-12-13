import Langlands.Covering.KazhdanPatterson.KPCentralQuotientProjection
import Langlands.Covering.KazhdanPatterson.LocalSplitSecondCountable
import Langlands.BaseChange.EllipticOrbitalCoefficientContinuityProof

/-! # Transfer of elliptic orbital continuity by a varying majorant -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands HarmonicAnalysis MeasureTheory Filter _root_.Topology
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

/-- A varying majorant version of dominated convergence. -/
theorem continuousAt_integral_of_continuousAt_majorant {X Y : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [MeasurableSpace Y] (μ : Measure Y) (f : X → Y → ℂ)
    (g : X → Y → ℝ) (a : X) (hf : ∀ y, ContinuousAt (fun x => f x y) a)
    (hg : ∀ y, ContinuousAt (fun x => g x y) a)
    (hi : ∀ᶠ x in 𝓝 a, Integrable (f x) μ ∧ Integrable (g x) μ ∧ ∀ y, ‖f x y‖ ≤ g x y)
    (hc : ContinuousAt (fun x => ∫ y, g x y ∂μ) a) :
    ContinuousAt (fun x => ∫ y, f x y ∂μ) a := by
  obtain ⟨hfa, hga, hba⟩ := hi.self_of_nhds
  let k := fun x y => max (‖f x y - f a y‖ - (g x y - g a y)) 0
  have hk : ∀ᶠ x in 𝓝 a, Integrable (k x) μ := by
    filter_upwards [hi] with x hx
    exact (((hx.1.sub hfa).norm.sub (hx.2.1.sub hga))).sup (integrable_zero _ _ _)
  have hk0 : Tendsto (fun x => ∫ y, k x y ∂μ) (𝓝 a) (𝓝 0) := by
    have hl : Tendsto (fun x => ∫ y, k x y ∂μ) (𝓝 a) (𝓝 (∫ _ : Y, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun y => g a y + g a y)
        (hk.mono fun _ h => h.aestronglyMeasurable) ?_ (hga.add hga) ?_
      · filter_upwards [hi] with x hx
        refine Eventually.of_forall fun y => ?_
        unfold k
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [norm_sub_le (f x y) (f a y), hx.2.2 y, hba y])
          (by linarith [hba y, norm_nonneg (f a y)])
      · refine Eventually.of_forall fun y => ?_
        have ht : ContinuousAt (fun x => k x y) a :=
          (((hf y).sub continuousAt_const).norm.sub ((hg y).sub continuousAt_const)).max
            continuousAt_const
        simpa [k] using ht.tendsto
    simpa using hl
  have hb : Tendsto (fun x => (∫ y, k x y ∂μ) + ((∫ y, g x y ∂μ) - ∫ y, g a y ∂μ))
      (𝓝 a) (𝓝 0) := by
    simpa only [sub_self, add_zero] using hk0.add (hc.tendsto.sub_const (∫ y, g a y ∂μ))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hi, hk] with x hx hkx
  change ‖(∫ y, f x y ∂μ) - ∫ y, f a y ∂μ‖ ≤ _
  have hsub : Integrable (fun y => g x y - g a y) μ := hx.2.1.sub hga
  rw [← integral_sub hx.1 hfa, ← integral_sub hx.2.1 hga,
    ← integral_add hkx hsub]
  apply norm_integral_le_of_norm_le (hkx.add hsub)
  exact Eventually.of_forall fun y => (sub_le_iff_le_add).mp (le_max_left _ _)

/-- The two local analytic properties needed in the orbital coefficient calculation. -/
def HasBoundedContinuousOrbitalAverage {E : Type} [Group E] [TopologicalSpace E]
    [MeasurableSpace (E ⧸ Subgroup.center E)] (μ : Measure (E ⧸ Subgroup.center E))
    (f : E → ℂ) (γ : E) : Prop :=
  let o := fun x q => f (centralConj x q)
  ∃ (U : Set E), IsOpen U ∧ γ ∈ U ∧ ∃ B : ℝ,
    (∀ x ∈ U, Integrable (o x) μ ∧ ∫ q, ‖o x q‖ ∂μ ≤ B) ∧
    ContinuousAt (fun x => ∫ q, o x q ∂μ) γ

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ}
  (G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection G))

local notation "E" => G.Extension
local notation "B" => GeneralLinear r F
local notation "Q" => E ⧸ Subgroup.center E

/-- The linear orbital theorem applied to a Schwartz majorant controls a continuous
function on the cover. The majorization is needed only for orbits near the given point. -/
theorem hasBoundedContinuousOrbitalAverage_of_schwartzMajorant (hr : 0 < r) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) :
    letI := D.topology
    letI : MeasurableSpace Q := borel Q
    ∀ (μ : Measure Q) [μ.IsHaarMeasure] (f : E → ℂ), Continuous f →
    ∀ (γ : E), IsRegularElliptic (projection G γ) →
    ∀ (h : B → ℂ), Continuous h →
      h ∈ HarishChandraSchwartz.schwartzSubmodule (minorSphericalWeight F r) (matrixHeight F r) →
      (∀ᶠ x in 𝓝 γ, ∀ q : Q, ‖f (centralConj x q)‖ ≤ (h (projection G (centralConj x q))).re) →
      HasBoundedContinuousOrbitalAverage μ f γ := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  have := localSplit_secondCountableTopology G D
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  let := centralQuotientMeasurableSpace F r
  have := centralQuotientBorelSpace F r
  intro μ _ f hf γ hγ h hh hS hmajor
  let p := kpCentralQuotientProjection G
  have hp : Measurable p := (continuous_kpCentralQuotientProjection G D).measurable
  have : (μ.map p).IsHaarMeasure := isHaarMeasure_map_kpCentralQuotientProjection G D hn hA μ
  have hlin : EllipticSchwartzOrbitalContinuityStatement.{0} :=
    ellipticSchwartzOrbitalContinuityReduction
      (ellipticSchwartzOrbitalUniformBoundReduction ellipticHeckeOrbitalLocalConstancy
        ellipticSchwartzOrbitalNearbyFiniteness)
  obtain ⟨o, ho, U, hU, hγU, C, hC, hcont⟩ := hlin F r hr (μ.map p) h hS (projection G γ) hγ
  let u := fun x q => f (centralConj x q)
  let g := fun x q => (o (projection G x) (p q)).re
  have he (x : E) (q : Q) : g x q = (h (projection G (centralConj x q))).re := by
    induction q using QuotientGroup.induction_on with
    | H y =>
      unfold g p
      rw [kpCentralQuotientProjection_mk, ho, centralConj_mk, map_mul, map_mul, map_inv]
  have hnear : ∀ᶠ x in 𝓝 γ, projection G x ∈ U ∧ ∀ q, ‖u x q‖ ≤ g x q := by
    filter_upwards [D.continuous_projection.continuousAt.eventually (hU.mem_nhds hγU), hmajor]
      with x hx hmaj
    exact ⟨hx, fun q => (hmaj q).trans_eq (he x q).symm⟩
  have haux (x : E) (hx : projection G x ∈ U) : Integrable (g x) μ ∧
      (∫ q, g x q ∂μ) = (∫ t, o (projection G x) t ∂μ.map p).re ∧ (∫ q, g x q ∂μ) ≤ C := by
    have hi := (hC _ hx).1
    have hm := hi.comp_measurable hp
    have heq : (∫ q, g x q ∂μ) = (∫ t, o (projection G x) t ∂μ.map p).re := by
      rw [integral_map hp.aemeasurable hi.aestronglyMeasurable]
      exact integral_re hm
    refine ⟨hm.re, heq, heq.trans_le ?_⟩
    exact (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans (hC _ hx).2)
  have hi : ∀ᶠ x in 𝓝 γ, Integrable (u x) μ ∧ Integrable (g x) μ ∧ ∀ q, ‖u x q‖ ≤ g x q := by
    filter_upwards [hnear] with x hx
    have hu : Continuous (u x) := hf.comp (continuous_centralConj x)
    have hgi := (haux x hx.1).1
    exact ⟨hgi.mono' hu.aestronglyMeasurable (Eventually.of_forall hx.2), hgi, hx.2⟩
  obtain ⟨V, hV, hVo, hγV⟩ := mem_nhds_iff.mp (hnear.and hi)
  refine ⟨V, hVo, hγV, C, ?_, ?_⟩
  · intro x hx
    obtain ⟨⟨hxU, hdom⟩, hix, hig, _⟩ := hV hx
    exact ⟨hix, (integral_mono hix.norm hig hdom).trans (haux x hxU).2.2⟩
  · refine continuousAt_integral_of_continuousAt_majorant μ u g γ ?hf ?hg hi ?_
    rotate_left 2
    · have hlim := Complex.continuous_re.continuousAt.tendsto.comp
        (hcont.comp D.continuous_projection.continuousAt.tendsto)
      change Tendsto (fun x => ∫ q, g x q ∂μ) _ (𝓝 (∫ q, g γ q ∂μ))
      rw [(haux γ hγU).2.1]
      exact hlim.congr' (hnear.mono fun x hx => (haux x hx.1).2.1.symm)
    · intro q
      simp only [u, centralConj_eq_out]
      exact (hf.comp ((continuous_const.mul continuous_id).mul continuous_const)).continuousAt
    · intro q
      simp only [he, centralConj_eq_out]
      exact (Complex.continuous_re.comp (hh.comp (D.continuous_projection.comp
        ((continuous_const.mul continuous_id).mul continuous_const)))).continuousAt

end Langlands.KazhdanPatterson
