import Langlands.Shimura.PEL.HarrisShelstadRankOneOrbitalLimit
import Batteries.Tactic.OpenPrivate

/-! # Comparison of quotient and discriminant measures for closed orbits -/

noncomputable section
open Langlands.QuotientIntegration Langlands.Shimura.KottwitzReal MeasureTheory
  MeasureTheory.Measure Set MulAction

namespace Langlands.RealReductive

set_option autoImplicit false
local notation "E" => ℝ × ℂ

open private abs_det_of_preserves_discriminant from
  Langlands.Shimura.PEL.HarrisShelstadRankOneAdjointMeasure

private theorem preservesFiber (L : E ≃ₗ[ℝ] E)
    (hL : ∀ p, rankOneQuadraticForm (-1) (L p) = rankOneQuadraticForm (-1) p) (s : ℝ) :
    MeasurePreserving L (rankOneFiberMeasure (-1) s) (rankOneFiberMeasure (-1) s) := by
  have hd := abs_det_of_preserves_discriminant (ε := -1) (by norm_num) L.toLinearMap hL
  have hvol : MeasurePreserving L volume volume := by
    refine ⟨L.toContinuousLinearEquiv.continuous.measurable, ?_⟩
    change Measure.map L.toLinearMap volume = volume
    have : Measure.IsAddHaarMeasure (volume : Measure E) := by
      change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℂ))
      infer_instance
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (LinearEquiv.isUnit_det' L).ne_zero,
      abs_inv, hd, inv_one, ENNReal.ofReal_one, one_smul]
  exact harrisShelstadRankOneFiberInvariance (-1) (by norm_num)
    L.toContinuousLinearEquiv.toHomeomorph hvol hL s

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

omit [T2Space G] in
private theorem orbitEmbedding (H : Subgroup G) [MulAction G E] [ContinuousSMul G E]
    (p : E) (hs : ∀ g : G, g ∈ H ↔ g • p = p) (hc : IsClosed (orbit G p)) :
    ∃ F : LeftQuotient H → E, Topology.IsClosedEmbedding F ∧ range F = orbit G p ∧
      ∀ g : G, F (leftQuotientMap H g) = g⁻¹ • p := by
  let O := orbit G p
  let x : O := ⟨p, mem_orbit_self p⟩
  let : LocallyCompactSpace O := hc.locallyCompactSpace
  let : ContinuousSMul G O :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  let F : LeftQuotient H → O := descend H (fun g => g⁻¹ • x) (by
    intro h g
    apply Subtype.ext
    change ((h.val * g)⁻¹ : G) • p = g⁻¹ • p
    have hh := (hs h.val).mp h.property
    rw [_root_.mul_inv_rev, mul_smul, inv_smul_eq_iff.mpr hh.symm])
  have hq := leftQuotient_isOpenQuotientMap H
  have he : IsHomeomorph F := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hq.isQuotientMap.continuous_iff.mpr (continuous_inv.smul continuous_const)
    · exact hq.isOpenMap_iff.mpr
        ((isOpenMap_smul_of_sigmaCompact x).comp (Homeomorph.inv G).isOpenMap)
    · intro q s he
      induction q using Quotient.inductionOn with
      | h g =>
        induction s using Quotient.inductionOn with
        | h k =>
          have h : (g⁻¹ : G) • p = k⁻¹ • p := congrArg Subtype.val he
          apply Quotient.sound
          apply QuotientGroup.rightRel_apply.mpr
          apply (hs (k * g⁻¹)).mpr
          rw [mul_smul, h, smul_inv_smul]
    · rintro ⟨q, ⟨g, hg⟩⟩
      refine ⟨leftQuotientMap H g⁻¹, Subtype.ext ?_⟩
      change (g⁻¹⁻¹ : G) • p = q
      rwa [inv_inv]
  refine ⟨Subtype.val ∘ F, hc.isClosedEmbedding_subtypeVal.comp he.isClosedEmbedding,
    ?_, fun _ => rfl⟩
  rw [he.surjective.range_comp, Subtype.range_coe]

/-- A fixed positive scalar compares all integrals on one closed orbit. -/
theorem rankOneOrbitComparison (H : Subgroup G) (hcomm : ∀ a b : H, a * b = b * a)
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    (L : G → E ≃ₗ[ℝ] E) (h1 : ∀ v, L 1 v = v)
    (hm : ∀ g h v, L (g * h) v = L g (L h v))
    (hcon : Continuous fun z : G × E => L z.1 z.2)
    (hL : ∀ g p, rankOneQuadraticForm (-1) (L g p) = rankOneQuadraticForm (-1) p)
    (p : E) (hs : ∀ g, g ∈ H ↔ L g p = p)
    (hr : range (fun g => L g p) = rankOneOrbit 1 p) (hc : IsClosed (rankOneOrbit 1 p))
    (hmass : rankOneFiberMeasure (-1) (rankOneQuadraticForm (-1) p) (rankOneOrbit 1 p) ≠ 0)
    (η : Measure (LeftQuotient H)) [IsFiniteMeasureOnCompacts η] (hne : η ≠ 0)
    (hinv : ∀ g, MeasurePreserving (rightTranslate H g) η η) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : E → ℂ, Continuous f →
      (∫ q, f (L (Quotient.out q)⁻¹ p) ∂η) = c • ∫ v in rankOneOrbit 1 p,
        f v ∂rankOneFiberMeasure (-1) (rankOneQuadraticForm (-1) p) := by
  let : MulAction G E := { smul := fun g v => L g v, one_smul := h1, mul_smul := hm }
  let : ContinuousSMul G E := ⟨hcon⟩
  change orbit G p = rankOneOrbit 1 p at hr
  obtain ⟨F, he, hF, hq⟩ := orbitEmbedding H p hs (hr.symm ▸ hc)
  have hme := he.measurableEmbedding
  let μ := rankOneFiberMeasure (-1) (rankOneQuadraticForm (-1) p)
  let ν := Measure.comap F μ
  have hmap : Measure.map F ν = μ.restrict (rankOneOrbit 1 p) := by
    rw [show ν = Measure.comap F μ from rfl, hme.map_comap, hF, hr]
  have hn : ν ≠ 0 := by
    rw [ne_eq, ← measure_univ_eq_zero, show ν = Measure.comap F μ from rfl, hme.comap_apply,
      image_univ, hF, hr]
    exact hmass
  have hi : ∀ g, MeasurePreserving (rightTranslate H g) ν ν := by
    intro g
    let T := rightTranslate H g
    have ht : ∀ q, F (T q) = L g⁻¹ (F q) := by
      intro q
      induction q using Quotient.inductionOn with
      | h k =>
        change F (leftQuotientMap H (k * g)) = g⁻¹ • F (leftQuotientMap H k)
        rw [hq, hq, _root_.mul_inv_rev, mul_smul]
    have hT : MeasurableEmbedding (T : LeftQuotient H → LeftQuotient H) := T.toMeasurableEquiv.measurableEmbedding
    refine ⟨hT.measurable, ?_⟩
    ext S hS
    change (Measure.map T (Measure.comap F μ)) S = Measure.comap F μ S
    rw [hT.map_apply, hme.comap_apply, hme.comap_apply]
    have hpre : F '' (T ⁻¹' S) = L g⁻¹ ⁻¹' (F '' S) := by
      ext v
      constructor
      · rintro ⟨q, hq', rfl⟩
        exact ⟨T q, hq', ht q⟩
      · rintro ⟨q, hq', heq⟩
        refine ⟨T.symm q, ?_, (L g⁻¹).injective ?_⟩
        · change T (T.symm q) ∈ S
          simpa only [T.apply_symm_apply] using hq'
        · rw [← ht, T.apply_symm_apply]
          exact heq
    rw [hpre]
    exact (preservesFiber (L g⁻¹) (hL _) _).measure_preimage
      (hme.measurableSet_image' hS).nullMeasurableSet
  let : TopologicalSpace.MetrizableSpace (LeftQuotient H) := he.isEmbedding.metrizableSpace
  let : LocallyCompactSpace (LeftQuotient H) := he.locallyCompactSpace
  let : SigmaCompactSpace (LeftQuotient H) := he.sigmaCompactSpace
  have : IsFiniteMeasureOnCompacts ν := IsFiniteMeasureOnCompacts.comap' μ he.continuous hme
  have hH : IsClosed (H : Set G) := by
    rw [show (H : Set G) = {g | g • p = p} from Set.ext hs]
    exact isClosed_eq (continuous_id.smul continuous_const) continuous_const
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : CommGroup H := { (inferInstance : Group H) with mul_comm := hcomm }
  borelize G
  borelize ↥H
  obtain ⟨c, hpos, hc'⟩ := exists_pos_smul_eq_of_rightInvariant_quotient H hH
    (haar : Measure H) η ν hne hn hinv hi
  refine ⟨c, hpos, fun f hf => ?_⟩
  have ho : ∀ q : LeftQuotient H, L (Quotient.out q)⁻¹ p = F q := by
    intro q
    exact (hq q.out).symm.trans (congrArg F q.out_eq)
  simp_rw [ho]
  rw [hc', integral_smul_measure, ENNReal.toReal_ofReal hpos.le,
    ← integral_map hme.measurable.aemeasurable hf.measurable.aestronglyMeasurable, hmap]

end Langlands.RealReductive
