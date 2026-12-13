import Langlands.Covering.KazhdanPatterson.KPRegularPowerChange
import Langlands.Covering.KazhdanPatterson.PowerNeighborhoods
import Langlands.BaseChange.RegularOrbitParameters

/-! # Simultaneous local branches at all roots of a regular matrix -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands Filter MeasureTheory Set _root_.Topology
open scoped NNReal Matrix.Norms.Operator

private theorem unit_power_open {F : Type} [NontriviallyNormedField F] [CompleteSpace F]
    {R : Type} [NormedRing R] [NormedAlgebra F R] [CompleteSpace R] {n : ℕ} (x : Rˣ)
    (h : Function.Surjective (fun z : R => ∑ i ∈ Finset.range n, x.val ^ (n - 1 - i) * z * x.val ^ i)) :
    Filter.map (· ^ n) (𝓝 x) = 𝓝 (x ^ n) := by
  apply Filter.map_injective (m := (Units.val : Rˣ → R)) Units.val_injective
  have hcomp : (Units.val : Rˣ → R) ∘ (fun g : Rˣ => g ^ n) =
      (fun a : R => a ^ n) ∘ (Units.val : Rˣ → R) := funext fun _ => Units.val_pow_eq_pow_val _ _
  rw [Filter.map_map, hcomp, ← Filter.map_map, Units.isOpenEmbedding_val.map_nhds_eq,
    Units.isOpenEmbedding_val.map_nhds_eq, Units.val_pow_eq_pow_val]
  apply (hasStrictFDerivAt_pow' (𝕜 := F) n (x := x.val)).map_nhds_eq_of_surj
  apply LinearMap.range_eq_top.mpr
  intro y
  obtain ⟨z, rfl⟩ := h y
  refine ⟨z, ?_⟩
  simp only [ContinuousLinearMap.coe_coe, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul, op_smul_eq_mul, ContinuousLinearMap.id_apply, Nat.pred_eq_sub_one]

private theorem matrix_power_open {F : Type} [NontriviallyNormedField F] [CompleteSpace F]
    {n r : ℕ} (hn : (n : F) ≠ 0) {x : GeneralLinear r F} (hx : IsRegularSemisimple (x ^ n)) :
    Filter.map (· ^ n) (𝓝 x) = 𝓝 (x ^ n) := by
  have : CompleteSpace (Matrix (Fin r) (Fin r) F) := inferInstanceAs (CompleteSpace (Fin r → Fin r → F))
  let he := LinearMap.equivOfIsUnitDet (isUnit_det_kpPowerLinearTerm hn hx)
  refine @unit_power_open F _ _ (Matrix (Fin r) (Fin r) F) _ _ this n x ?_
  intro y
  obtain ⟨z, rfl⟩ := he.surjective y
  refine ⟨z * ((x ^ (n - 1))⁻¹).val, ?_⟩
  dsimp only [he]
  rw [LinearMap.equivOfIsUnitDet_apply, kpPowerLinearTerm, LinearMap.sum_apply,
    ← Finset.sum_range_reflect (fun i => (linearAdjoint x ^ i) z) n]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← kpLinearAdjoint_pow, linearAdjoint_apply]
  have hi' := Finset.mem_range.mp hi
  have hp : x ^ (n - 1) = x ^ i * x ^ (n - 1 - i) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  simp only [hp, mul_inv_rev, Units.val_mul, ← Units.val_pow_eq_pow_val,
    mul_assoc, Units.inv_mul, mul_one]

private theorem simultaneous_branches {G : Type} [TopologicalSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (p : G → G) (hp : Continuous p) (μ : Measure G)
    (d : G → ℝ≥0) (y : G) (C : Set G) (hC : C ∈ 𝓝 y) (hc : IsCompact (p ⁻¹' C))
    (hop : ∀ t : {g // p g = y}, Filter.map p (𝓝 t.val) = 𝓝 y)
    (hloc : ∀ t : {g // p g = y}, ∃ U V : Set G, IsOpen U ∧ t.val ∈ U ∧ IsOpen V ∧
      BijOn p U V ∧ (μ.restrict U).map p = d t.val • μ.restrict V)
    (W : {g // p g = y} → Set G) (hw : ∀ t, W t ∈ 𝓝 t.val) :
    {g | p g = y}.Finite ∧ ∃ (V : Set G) (D : {g // p g = y} → Set G),
      IsOpen V ∧ y ∈ V ∧ (p ⁻¹' V = ⋃ t, D t) ∧ Pairwise (fun i j => Disjoint (D i) (D j)) ∧
      ∀ t, IsOpen (D t) ∧ t.val ∈ D t ∧ D t ⊆ W t ∧ BijOn p (D t) V ∧
        (μ.restrict (D t)).map p = d t.val • μ.restrict V := by
  let S := {g | p g = y}
  choose U A hu ht _ hb hm using hloc
  have hsc : IsCompact S := by
    have hs : IsClosed S := isClosed_eq hp continuous_const
    exact hc.of_isClosed_subset hs fun g hg => show p g ∈ C from
      (show p g = y from hg).symm ▸ mem_of_mem_nhds hC
  have hfin : S.Finite := by
    apply hsc.finite
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro g hg
    let t : {g // p g = y} := ⟨g, hg⟩
    refine ⟨U t, hu t, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨ht t, hg⟩, ?_⟩⟩
    intro b hb'
    exact (hb t).injOn hb'.1 (ht t) ((show p b = y from hb'.2).trans t.property.symm)
  let : Finite {g // p g = y} := hfin.to_subtype
  obtain ⟨E, hE, hdis⟩ := hfin.t2_separation
  let B (t : {g // p g = y}) := U t ∩ (E t.val ∩ interior (W t))
  have hBo (t) : IsOpen (B t) := (hu t).inter ((hE t.val).2.inter isOpen_interior)
  have hBt (t) : t.val ∈ B t := ⟨ht t, (hE t.val).1, mem_interior_iff_mem_nhds.mpr (hw t)⟩
  have hI : (⋂ t, p '' B t) ∈ 𝓝 y := by
    refine Filter.iInter_mem.mpr fun t => ?_
    rw [← hop t]
    exact image_mem_map ((hBo t).mem_nhds (hBt t))
  have hbad : (p '' ((p ⁻¹' C) \ ⋃ t, B t))ᶜ ∈ 𝓝 y := by
    apply ((hc.diff (isOpen_iUnion hBo)).image hp).isClosed.isOpen_compl.mem_nhds
    rintro ⟨g, hg, hgy⟩
    exact hg.2 (mem_iUnion.mpr ⟨⟨g, hgy⟩, hBt _⟩)
  obtain ⟨V, hV, hVo, hy⟩ := mem_nhds_iff.mp (inter_mem hI (inter_mem hC hbad))
  let D (t : {g // p g = y}) := p ⁻¹' V ∩ U t
  have hsub (t) : V ⊆ p '' B t := fun z hz => mem_iInter.mp (hV hz).1 t
  have hDB (t) : D t ⊆ B t := by
    intro g hg
    obtain ⟨b, hb', he⟩ := hsub t hg.1
    exact (hb t).injOn hb'.1 hg.2 he ▸ hb'
  refine ⟨hfin, V, D, hVo, hy, ?_, ?_, ?_⟩
  · ext g
    constructor
    · intro hg
      obtain ⟨hgC, hgb⟩ := (hV hg).2
      have hgB : g ∈ ⋃ t, B t := by
        by_contra hn
        exact hgb ⟨g, ⟨hgC, hn⟩, rfl⟩
      obtain ⟨t, hgt⟩ := mem_iUnion.mp hgB
      exact mem_iUnion.mpr ⟨t, hg, hgt.1⟩
    · intro hg
      obtain ⟨_, hgt⟩ := mem_iUnion.mp hg
      exact hgt.1
  · intro i j hij
    exact (hdis i.property j.property (fun e => hij (Subtype.ext e))).mono
      (fun _ hg => (hDB i hg).2.1) (fun _ hg => (hDB j hg).2.1)
  · intro t
    have hVA : V ⊆ A t := by
      intro z hz
      obtain ⟨g, hg, rfl⟩ := hsub t hz
      exact (hb t).mapsTo hg.1
    refine ⟨(hVo.preimage hp).inter (hu t), ⟨show p t.val ∈ V by rw [t.property]; exact hy, ht t⟩,
      fun g hg => interior_subset (hDB t hg).2.2, ⟨fun _ h => h.1,
      (hb t).injOn.mono inter_subset_right, ?_⟩, ?_⟩
    · intro z hz
      obtain ⟨g, hg, rfl⟩ := hsub t hz
      exact ⟨g, ⟨hz, hg.1⟩, rfl⟩
    · have h := congrArg (fun ν : Measure G => ν.restrict V) (hm t)
      simp only [Measure.restrict_map hp.measurable hVo.measurableSet,
        Measure.restrict_smul, Measure.restrict_restrict (hp.measurable hVo.measurableSet),
        Measure.restrict_restrict hVo.measurableSet, inter_eq_self_of_subset_left hVA] at h
      exact h

/-- The power map over a neighborhood of a regular semisimple element splits
into finitely many disjoint branches inside arbitrary prescribed neighborhoods
of its roots, with exact pushforward measures. -/
def KPRegularPowerBranchesStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {r n : ℕ}, (n : F) ≠ 0 → ∀ (y : GeneralLinear r F), IsRegularSemisimple y →
    ∀ [MeasurableSpace (GeneralLinear r F)] [BorelSpace (GeneralLinear r F)]
      (μ : Measure (GeneralLinear r F)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
      (W : {g : GeneralLinear r F // g ^ n = y} → Set (GeneralLinear r F)),
    (∀ t, W t ∈ 𝓝 t.val) → {g : GeneralLinear r F | g ^ n = y}.Finite ∧
      ∃ (V : Set (GeneralLinear r F)) (D : {g : GeneralLinear r F // g ^ n = y} → Set (GeneralLinear r F)),
      IsOpen V ∧ y ∈ V ∧ ((· ^ n) ⁻¹' V = ⋃ t, D t) ∧ Pairwise (fun i j => Disjoint (D i) (D j)) ∧
      ∀ t, IsOpen (D t) ∧ t.val ∈ D t ∧ D t ⊆ W t ∧ BijOn (· ^ n) (D t) V ∧
        (μ.restrict (D t)).map (· ^ n) =
          (residueAbsoluteNNReal F (kpPowerLinearTerm n t.val).det)⁻¹ • μ.restrict V

theorem kpRegularPowerBranches : KPRegularPowerBranchesStatement := by
  intro F _ _ _ _ _ r n hn y hy _ _ μ _ _ W hw
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  obtain ⟨C, hC, hyC, hc⟩ := exists_compact_subset (BaseChange.isOpen_regularSemisimple (F := F) r)
    (show y ∈ {g | IsRegularSemisimple g} from hy)
  have hcomp := kpRegularPowerCompactness (show n ≠ 0 by rintro rfl; simp at hn) C hC (fun _ h => hc h)
  refine simultaneous_branches (· ^ n) (continuous_id'.pow n) μ
    (fun t => (residueAbsoluteNNReal F (kpPowerLinearTerm n t).det)⁻¹) y C
    (mem_interior_iff_mem_nhds.mp hyC) hcomp ?_ ?_ W hw
  · intro t
    let : NontriviallyNormedField F := LocalGalois.localNormedField F
    let : CompleteSpace F := LocalGalois.localNormedField_complete F
    rw [matrix_power_open hn (show IsRegularSemisimple (t.val ^ n) by rw [t.property]; exact hy),
      t.property]
  · intro t
    exact kpRegularPowerChange hn t.val (by rw [t.property]; exact hy) μ

end Langlands.KazhdanPatterson
