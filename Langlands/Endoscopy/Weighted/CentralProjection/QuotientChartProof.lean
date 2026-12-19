import Langlands.Endoscopy.Weighted.CentralProjection.QuotientChart
import Langlands.Analysis.Local.QuotientCompactOpenOrbitProof
import Langlands.Analysis.Local.QuotientInvariantComparison

/-! # Compatibility of the quotient measures on a covering orbit -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CentralProjection

open QuotientIntegration MeasureTheory MeasureTheory.Measure Topology
open scoped ENNReal

universe u v

section
variable {G : Type u} {H : Type v} [Group G] [Group H]
variable {j : H →* G} {T : Subgroup G} {S : Subgroup H} {a : G}

@[simp] theorem chart_mk (hs : IsStabilizer j T S a) (h : H) :
    chart hs (Quotient.mk _ h) = Quotient.mk _ (a * j h) := rfl

theorem chart_injective (hs : IsStabilizer j T S a) : Function.Injective (chart hs) := by
  intro x y
  induction x using Quotient.inductionOn with
  | h x =>
    induction y using Quotient.inductionOn with
    | h y =>
      rw [chart_mk, chart_mk, Quotient.eq, Quotient.eq, QuotientGroup.rightRel_apply,
        QuotientGroup.rightRel_apply, hs]
      simp only [map_mul, map_inv, mul_inv_rev, mul_assoc, imp_self]

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H]

theorem chart_right (hs : IsStabilizer j T S a) (h : H) (x : LeftQuotient S) :
    chart hs (rightTranslate S h x) = rightTranslate T (j h) (chart hs x) := by
  induction x using Quotient.inductionOn with
  | h x => simp [mul_assoc]

private theorem open_of_compact_patches {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f) (hi : Function.Injective f)
    (hp : ∀ x, ∃ C : Set X, x ∈ C ∧ IsCompact C ∧ IsOpen (f '' C)) : IsOpenEmbedding f := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hf hi ?_
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨C, hC, hc, ho⟩ := hp x
  refine ⟨f '' C \ f '' (C \ U), ?_, ho.sdiff (((hc.diff hU).image hf).isClosed),
    Set.mem_image_of_mem f hC, ?_⟩
  · rintro _ ⟨⟨y, hy, rfl⟩, hd⟩
    exact Set.mem_image_of_mem f (by by_contra hn; exact hd ⟨y, ⟨hy, hn⟩, rfl⟩)
  · rintro ⟨y, ⟨_, hy⟩, heq⟩
    exact hy ((hi heq).symm ▸ hx)

private theorem chart_open (hj : Continuous j) (ht : IsClosed (T : Set G))
    (hs : IsStabilizer j T S a) (C : Set (LeftQuotient S)) (hc : IsCompact C)
    (hone : leftQuotientMap S 1 ∈ C) (ho : IsOpen (chart hs '' C)) :
    IsOpenEmbedding (chart hs) := by
  let := leftQuotient_t2Space T ht
  have hcont : Continuous (chart hs) := by
    apply (leftQuotient_isOpenQuotientMap S).isQuotientMap.continuous_iff.mpr
    exact (leftQuotient_isOpenQuotientMap T).continuous.comp (continuous_const.mul hj)
  refine open_of_compact_patches hcont (chart_injective hs) ?_
  intro x
  induction x using Quotient.inductionOn with
  | h h =>
    refine ⟨rightTranslate S h '' C, ⟨_, hone, by simp⟩,
      hc.image (rightTranslate S h).continuous, ?_⟩
    rw [Set.image_image, show (fun x => chart hs (rightTranslate S h x)) =
      (fun x => rightTranslate T (j h) (chart hs x)) from funext (chart_right hs h),
      ← Set.image_image]
    exact (rightTranslate T (j h)).isOpenMap _ ho

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
private theorem chart_image (hs : IsStabilizer j T S a)
    [MeasurableSpace G] [MeasurableSpace H] [MeasurableSpace T] [MeasurableSpace S]
    {dg : Measure G} {dh : Measure H} {dt : Measure T} {ds : Measure S}
    (P : LocalProduct j T S a dg dh dt ds) :
    chart hs '' (leftQuotientMap S '' (P.V : Set H)) =
      (fun k => leftQuotientMap T (a * k)) '' (P.K : Set G) := by
  rw [Set.image_image]
  ext q
  constructor
  · rintro ⟨h, hv, rfl⟩
    exact ⟨j h, (P.product _).mpr ⟨1, P.one_mem, h, hv, (one_mul _).symm⟩, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨z, hz, v, hv, rfl⟩ := (P.product k).mp hk
    refine ⟨v, hv, Quotient.sound ?_⟩
    change QuotientGroup.rightRel T (a * j v) (a * (z * j v))
    rw [QuotientGroup.rightRel_apply]
    simpa only [mul_inv_rev, mul_assoc, mul_inv_cancel_left] using P.central_mem z hz

end

private theorem orbit_mass {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {T : Subgroup G} (ht : IsClosed (T : Set G))
    [MeasurableSpace T] [BorelSpace T] [MeasurableSpace (LeftQuotient T)]
    [BorelSpace (LeftQuotient T)] {dg : Measure G} {dt : Measure T}
    [IsHaarMeasure dg] [IsHaarMeasure dt] [dt.Regular] [IsMulRightInvariant dt]
    {ν : Measure (LeftQuotient T)} (hv : IsCompatible T dg dt ν)
    (K : OpenSubgroup G) (hk : IsCompact (K : Set G)) (a : G) :
    let B := (fun k => leftQuotientMap T (a * k)) '' (K : Set G)
    let c := dt {t : T | a⁻¹ * t.val * a ∈ K}
    ν B = c⁻¹ * dg (K : Set G) ∧ 0 < ν B ∧ ν B < ∞ := by
  obtain ⟨hc, hf, heq⟩ := compactOpenOrbitMeasure T ht dg dt K hk ν hv a
  dsimp only
  have hm := congrArg (fun m : Measure (LeftQuotient T) => m Set.univ) heq
  have hcont : Continuous (fun k => leftQuotientMap T (a * k)) :=
    (leftQuotient_isOpenQuotientMap T).continuous.comp (continuous_const.mul continuous_id)
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Measure.smul_apply,
    smul_eq_mul, Measure.map_apply hcont.measurable MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at hm
  refine ⟨hm, ?_⟩
  rw [hm]
  exact ⟨ENNReal.mul_pos_iff.mpr ⟨ENNReal.inv_pos.mpr hf.ne, K.isOpen.measure_pos dg ⟨1, K.one_mem⟩⟩,
    ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr hc.ne').lt_top hk.measure_lt_top⟩

private theorem chart_comap_invariant {G : Type u} {H : Type v} [Group G] [Group H]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H]
    {j : H →* G} {T : Subgroup G} {S : Subgroup H} {a : G} (hs : IsStabilizer j T S a)
    [MeasurableSpace (LeftQuotient T)] [BorelSpace (LeftQuotient T)]
    [MeasurableSpace (LeftQuotient S)] [BorelSpace (LeftQuotient S)]
    {ν : Measure (LeftQuotient T)}
    (hinv : ∀ g, MeasurePreserving (rightTranslate T g) ν ν)
    (ho : IsOpenEmbedding (chart hs)) (h : H) :
    MeasurePreserving (rightTranslate S h) (ν.comap (chart hs)) (ν.comap (chart hs)) := by
  refine ⟨(rightTranslate S h).measurable, ?_⟩
  ext U hU
  have he := ho.measurableEmbedding
  rw [Measure.map_apply (rightTranslate S h).measurable hU, he.comap_apply, he.comap_apply]
  have heq : chart hs '' (rightTranslate S h ⁻¹' U) = rightTranslate T (j h) ⁻¹' (chart hs '' U) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, hy, chart_right hs h y⟩
    · rintro ⟨y, hy, he'⟩
      refine ⟨(rightTranslate S h).symm y, by simpa using hy, ?_⟩
      apply (rightTranslate T (j h)).injective
      rw [← chart_right, Homeomorph.apply_symm_apply, he']
  rw [heq, ← Measure.map_apply (hinv (j h)).measurable (he.measurableSet_image' hU),
    (hinv (j h)).map_eq]

private theorem cancel_factor {c b d : ℝ≥0∞} (hc : 0 < c) (hf : c < ∞) :
    (c * b)⁻¹ * (c * d) = b⁻¹ * d := by
  rw [ENNReal.mul_inv (.inl hc.ne') (.inl hf.ne), mul_mul_mul_comm,
    ENNReal.inv_mul_cancel hc.ne' hf.ne, one_mul]

theorem quotientChart : QuotientChartStatement.{u,v} := by
  intro G H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j hj T S ht hs' _ _ _ _ _ _ _ _
    dg dh dt ds _ _ _ _ _ _ _ _ _ _ ν ν' hv hv' a hs P
  let C := leftQuotientMap S '' (P.V : Set H)
  have hc : IsCompact C := P.compactV.image (leftQuotient_isOpenQuotientMap S).continuous
  have ho : IsOpen (chart hs '' C) := by
    unfold C
    rw [chart_image hs P]
    exact ((leftQuotient_isOpenQuotientMap T).isOpenMap.comp
      (Homeomorph.mulLeft a).isOpenMap) _ P.K.isOpen
  have he := chart_open hj ht hs C hc (Set.mem_image_of_mem _ P.V.one_mem) ho
  refine ⟨he, ?_⟩
  let m := ν.comap (chart hs)
  have hmass : m C = ν' C ∧ 0 < ν' C ∧ ν' C < ∞ := by
    have h := orbit_mass hs' hv' P.V P.compactV 1
    simp only [one_mul, inv_one, mul_one] at h
    refine ⟨?_, h.2⟩
    unfold m C
    rw [he.measurableEmbedding.comap_apply, chart_image hs P,
      (orbit_mass ht hv P.K P.compactK a).1, P.ambient, P.stabilizer, h.1]
    exact cancel_factor P.pos P.finite
  have hne : m ≠ 0 := by
    intro h
    exact hmass.2.1.ne' (hmass.1.symm.trans (by rw [h]; rfl))
  let : ν.Regular := hv.regular
  let : ν'.Regular := hv'.regular
  let : m.Regular := Measure.Regular.comap' ν he
  obtain ⟨c, _, hcm⟩ := exists_pos_smul_eq_of_rightInvariant_quotient S hs' ds m ν'
    hne hv'.nonzero (chart_comap_invariant hs hv.right_invariant he) hv'.right_invariant
  have hc1 : ENNReal.ofReal c = 1 := by
    apply (ENNReal.mul_left_inj hmass.2.1.ne' hmass.2.2.ne).mp
    have h := hmass.1
    rw [hcm, Measure.smul_apply, smul_eq_mul] at h
    rwa [one_mul]
  rw [hc1, one_smul] at hcm
  rw [← hcm]
  exact he.measurableEmbedding.map_comap ν

end Langlands.Endoscopy.Weighted.CentralProjection
