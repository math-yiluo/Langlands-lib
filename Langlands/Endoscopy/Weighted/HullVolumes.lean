import Langlands.Endoscopy.Weighted.HullSubdivision
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.RingTheory.Finiteness.Basic

/-! # An additive bound on the volumes of finite hulls -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open MeasureTheory Set Module
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

private theorem hull_null {s : Finset E} (hs : s.card ≤ finrank ℝ E) :
    μ (convexHull ℝ (s : Set E)) = 0 := by
  apply measure_mono_null (convexHull_subset_affineSpan _)
  apply μ.addHaar_affineSubspace
  have h : (s : Set E).encard ≤ finrank ℝ E := by
    rw [encard_coe_eq_coe_finsetCard]
    exact_mod_cast hs
  simpa using affineSpan_image_ne_top_of_encard_le_finrank ℝ s.finite_toSet h (id : E → E)

namespace IsVertexSubdivision

omit [MeasurableSpace E] [BorelSpace E] in
theorem card_le {S : Finset E} {C : Finset (Finset E)} (H : IsVertexSubdivision S C)
    {s} (hs : s ∈ C) : s.card ≤ finrank ℝ E + 1 := by
  simpa [finrank_prod, add_comm] using (H.independent s hs).fintype_card_le_finrank

/-- Distinct members have null intersection, even when one contains another. -/
theorem measureReal {S : Finset E} {C : Finset (Finset E)} (H : IsVertexSubdivision S C) :
    μ.real (convexHull ℝ (S : Set E)) = ∑ s ∈ C, μ.real (convexHull ℝ (s : Set E)) := by
  classical
  rw [H.cover]
  refine measureReal_biUnion_finset₀ (f := fun s : Finset E => convexHull ℝ (s : Set E))
    ?_ (fun s _ => (s.finite_toSet.isCompact_convexHull ℝ).measurableSet.nullMeasurableSet)
    (fun s _ => (s.finite_toSet.isCompact_convexHull ℝ).measure_ne_top)
  intro s hs t ht hne
  apply measure_mono_null (H.meet s hs t ht)
  rw [← Finset.coe_inter]
  apply hull_null
  by_cases h : s ∩ t = s
  · have ht' : s ∩ t ⊂ t := ⟨Finset.inter_subset_right, fun h' =>
      hne (h.symm.trans (Finset.Subset.antisymm Finset.inter_subset_right h'))⟩
    exact Nat.le_of_lt_succ ((Finset.card_lt_card ht').trans_le (H.card_le ht))
  · have hs' : s ∩ t ⊂ s := ⟨Finset.inter_subset_left, fun h' =>
      h (Finset.Subset.antisymm Finset.inter_subset_left h')⟩
    exact Nat.le_of_lt_succ ((Finset.card_lt_card hs').trans_le (H.card_le hs))

end IsVertexSubdivision

variable {d n : ℕ} (b : Basis (Fin d) ℝ E) (g : Fin n → E)

/-- Integer span of the signed volumes of simplices obtained by taking
the origin and any ordered list of `d` of the given generators. -/
def hullVolumeSpan : Submodule ℤ ℝ :=
  Submodule.span ℤ (range fun r : Fin d → Fin n =>
    b.det (g ∘ r) * μ.real (convexHull ℝ (insert 0 (range b))))

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem hullVolumeSpan_fg : (hullVolumeSpan μ b g).FG :=
  Submodule.fg_span (finite_range _)

namespace HullVolumes

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem det_mem (v : Fin d → E)
    (hv : ∀ i, v i ∈ Submodule.span ℤ (range g)) :
    b.det v * μ.real (convexHull ℝ (insert 0 (range b))) ∈ hullVolumeSpan μ b g := by
  let D := b.det.toMultilinearMap.restrictScalars ℤ
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hv i)
  have he : b.det v = ∑ r : Fin d → Fin n, D (fun i => c i (r i) • g (r i)) := by
    rw [← D.map_sum (α := fun _ => Fin n) (fun i j => c i j • g j)]
    simp only [hc]
    rfl
  rw [he, Finset.sum_mul]
  apply Submodule.sum_mem
  intro r _
  rw [D.map_smul_univ (fun i => c i (r i)) (fun i => g (r i)), smul_mul_assoc]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

private theorem simplex (x : E) (v : Fin d → E) :
    μ.real (convexHull ℝ (x +ᵥ insert (0 : E) (range v))) =
      |b.det v| * μ.real (convexHull ℝ (insert 0 (range b))) := by
  let f := b.constr ℝ v
  have he : f ∘ b = v := funext (b.constr_basis ℝ v)
  have hd : b.det v = LinearMap.det f := by
    simpa [he, b.det_self] using b.det_comp f b
  have him : f '' insert 0 (range b) = insert 0 (range v) := by
    rw [image_insert_eq, map_zero, ← range_comp, he]
  unfold Measure.real
  rw [convexHull_vadd, measure_vadd, ← him, ← f.image_convexHull, μ.addHaar_image_linearMap,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), hd]

private theorem simplex_mem (s : Finset E)
    (hc : s.card = d + 1) (hs : ∀ y ∈ s, y ∈ Submodule.span ℤ (range g)) :
    μ.real (convexHull ℝ (s : Set E)) ∈ hullVolumeSpan μ b g := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have hcard : (s.erase x).card = d := by rw [Finset.card_erase_of_mem hx, hc, Nat.add_sub_cancel]
  let e : Fin d ≃ ↥(s.erase x) := (Finset.equivFinOfCardEq hcard).symm
  let v (i : Fin d) := (e i : E) - x
  have hv (i : Fin d) : v i ∈ Submodule.span ℤ (range g) :=
    Submodule.sub_mem _ (hs _ (Finset.mem_of_mem_erase (e i).property)) (hs _ hx)
  have hr : range (fun i => (e i : E)) = ↑(s.erase x) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).property
    · intro hy
      exact ⟨e.symm ⟨y, hy⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩
  have him : x +ᵥ insert (0 : E) (range v) = (s : Set E) := by
    rw [vadd_set_insert, vadd_set_range]
    simp only [vadd_eq_add, add_zero, v, add_sub_cancel, hr]
    rw [← Finset.coe_insert, Finset.insert_erase hx]
  rw [← him, simplex μ b x v]
  have h := det_mem μ b g v hv
  rcases le_total 0 (b.det v) with hpos | hneg
  · rwa [abs_of_nonneg hpos]
  · rw [abs_of_nonpos hneg, neg_mul]
    exact Submodule.neg_mem _ h

end HullVolumes

/-- Every finite hull in the given integral span has volume in one fixed
finitely generated additive group. -/
theorem hullVolume_mem (s : Finset E) (hs : ∀ y ∈ s, y ∈ Submodule.span ℤ (range g)) :
    μ.real (convexHull ℝ (s : Set E)) ∈ hullVolumeSpan μ b g := by
  obtain ⟨C, hC⟩ := exists_vertexSubdivision s
  rw [hC.measureReal μ]
  apply Submodule.sum_mem
  intro t ht
  rcases (hC.card_le ht).eq_or_lt with h | h
  · apply HullVolumes.simplex_mem μ b g t
    · simpa [finrank_eq_card_basis b] using h
    · exact fun y hy => hs y (hC.subset t ht hy)
  · rw [Measure.real, hull_null μ (Nat.le_of_lt_succ h), ENNReal.toReal_zero]
    exact Submodule.zero_mem _

theorem exists_fg_hullVolumes (L : Submodule ℤ E) (hL : L.FG) :
    ∃ M : Submodule ℤ ℝ, M.FG ∧ ∀ s : Set E, s.Finite → s ⊆ L →
      μ.real (convexHull ℝ s) ∈ M := by
  obtain ⟨n, g, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hL
  refine ⟨_, hullVolumeSpan_fg μ (finBasis ℝ E) g, ?_⟩
  intro s hs h
  rw [← hs.coe_toFinset]
  exact hullVolume_mem μ _ _ _ fun y hy => h (hs.mem_toFinset.mp hy)

end Langlands.Endoscopy.Weighted
