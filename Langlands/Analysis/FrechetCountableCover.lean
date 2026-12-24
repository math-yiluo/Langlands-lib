import Langlands.Analysis.FrechetOpenMapping
import Mathlib.Topology.Baire.BaireMeasurable

/-! # A countable family of linear maps covering a Baire space -/

noncomputable section
open Filter Set
open scoped Topology Uniformity Pointwise
set_option autoImplicit false
namespace Langlands.Analysis

section Single
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul ℝ E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] (T : E →L[ℝ] F)
  (hT : ¬ IsMeagre (range T))

omit [IsUniformAddGroup E] [IsTopologicalAddGroup F] in
include hT in
private theorem image_not_meagre {U : Set E} (hU : U ∈ 𝓝 0) : ¬ IsMeagre (T '' U) := by
  intro hm
  let c (n : ℕ) := (1 / 2 : ℝ) ^ n
  have hc : Tendsto c atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
  have hs : ∀ n, IsMeagre ((fun y : F => c n • y) ⁻¹' (T '' U)) := fun n =>
    hm.preimage_of_isOpenMap (continuous_const_smul _) (isOpenMap_smul₀ (by dsimp [c]; positivity))
  apply hT
  refine (isMeagre_iUnion hs).mono ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨n, hn⟩ := ((hc.zero_smul_const x).eventually_mem hU).exists
  exact mem_iUnion.mpr ⟨n, c n • x, hn, map_smul T _ _⟩

include hT in
private theorem closure_image_nhds {U : Set E} (hU : U ∈ 𝓝 0) :
    closure (T '' U) ∈ 𝓝 (0 : F) := by
  have hsub : (fun p : E × E => p.1 - p.2) ⁻¹' U ∈ 𝓝 ((0 : E), (0 : E)) :=
    (continuous_fst.sub continuous_snd).continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨V, hV, W, hW, hw⟩ := mem_nhds_prod_iff.mp hsub
  let B := T '' (V ∩ W)
  have hB : ¬ IsNowhereDense B := fun h => image_not_meagre T hT (inter_mem hV hW) h.isMeagre
  obtain ⟨b, hb⟩ := Set.nonempty_iff_ne_empty.mpr hB
  have hb' : closure B ∈ 𝓝 b := mem_interior_iff_mem_nhds.mp hb
  have hadd : Tendsto (fun z : F => z + b) (𝓝 0) (𝓝 b) := by
    have ht : Continuous (fun z : F => z + b) := continuous_id.add continuous_const
    simpa using ht.tendsto 0
  apply mem_of_superset (hadd.eventually_mem hb')
  intro z hz
  have hp : (z + b, b) ∈ closure (B ×ˢ B) := by
    rw [closure_prod_eq]
    exact ⟨hz, mem_of_mem_nhds hb'⟩
  have hd := mem_closure_image (f := fun p : F × F => p.1 - p.2)
    (continuous_fst.sub continuous_snd).continuousAt hp
  rw [add_sub_cancel_right] at hd
  refine closure_mono ?_ hd
  rintro _ ⟨⟨_, _⟩, ⟨⟨v, hv, rfl⟩, ⟨w, hw', rfl⟩⟩, rfl⟩
  exact ⟨v - w, hw (show (v, w) ∈ V ×ˢ W from ⟨hv.1, hw'.2⟩), map_sub T _ _⟩

include hT in
/-- Nonmeagreness of the range suffices for surjectivity. Approximate the
residual by successively smaller corrections in the complete source. -/
theorem surjective_of_range_not_meagre [FirstCountableTopology E] [CompleteSpace E]
    [FirstCountableTopology F] [T2Space F] : Function.Surjective T := by
  classical
  obtain ⟨U, hU, hu⟩ := IsTopologicalAddGroup.exists_antitone_basis_nhds_zero E
  obtain ⟨V, hV, _⟩ := IsTopologicalAddGroup.exists_antitone_basis_nhds_zero F
  let W (n : ℕ) := V n ∩ closure (T '' U (n + 1))
  have hw (n : ℕ) : W n ∈ 𝓝 (0 : F) :=
    inter_mem (hV.mem_of_mem trivial) (closure_image_nhds T hT (hU.mem_of_mem trivial))
  intro y
  have hc : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
  obtain ⟨k, hk⟩ := ((hc.zero_smul_const y).eventually_mem (hw 0)).exists
  let c := (1 / 2 : ℝ) ^ k
  let L (n : ℕ) := {x : E // c • y - T x ∈ W n}
  have step (n : ℕ) (x : L n) : ∃ z : L (n + 1), z.val - x.val ∈ U (n + 1) := by
    let r := c • y - T x.val
    have hr : r ∈ closure (T '' U (n + 1)) := x.prop.2
    have hh : Tendsto (fun q : F => r - q) (𝓝 r) (𝓝 0) := by
      have ht : Continuous (fun q : F => r - q) := continuous_const.sub continuous_id
      simpa using ht.tendsto r
    obtain ⟨_, hnew, z, hz, rfl⟩ := mem_closure_iff_nhds.mp hr _ (hh.eventually_mem (hw (n + 1)))
    refine ⟨⟨x.val + z, ?_⟩, by simpa using hz⟩
    rw [map_add, ← sub_sub]
    exact hnew
  let x : ∀ n, L n := Nat.rec ⟨0, by simpa [c] using hk⟩ (fun n z => (step n z).choose)
  have hx (n : ℕ) : (x (n + 1)).val - (x n).val ∈ U (n + 1) := (step n (x n)).choose_spec
  have htail (a b : ℕ) (hab : a ≤ b) : (x b).val - (x a).val ∈ U a := by
    exact Nat.decreasingInduction'
      (fun j _ _ ih => hu j ⟨_, ih, _, hx j, sub_add_sub_cancel _ _ _⟩) hab
      (by rw [sub_self]; exact mem_of_mem_nhds (hU.mem_of_mem trivial))
  have hbase : (𝓤 E).HasBasis (fun _ : ℕ => True) fun j =>
      (fun p : E × E => p.1 - p.2) ⁻¹' U j := by
    rw [uniformity_eq_comap_nhds_zero_swapped]
    exact hU.toHasBasis.comap _
  have hcs : CauchySeq (fun n => (x n).val) :=
    hbase.cauchySeq_iff'.mpr fun j _ => ⟨j, htail j⟩
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcs
  have hres : Tendsto (fun n => c • y - T (x n).val) atTop (𝓝 0) := by
    apply (atTop_basis.tendsto_iff hV.toHasBasis).mpr
    exact fun j _ => ⟨j, trivial, fun n hn => hV.antitone hn (x n).prop.1⟩
  have he : c • y - T z = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.sub ((T.continuous.tendsto z).comp hz)) hres
  exact ⟨c⁻¹ • z, by rw [map_smul, ← sub_eq_zero.mp he, inv_smul_smul₀ (by dsimp [c]; positivity)]⟩

end Single

variable {ι : Type*} {E : ι → Type*} {F : Type*}
  [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, UniformSpace (E i)]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- Every vector admits a preimage in some member of the family. -/
def LinearCover (T : ∀ i, E i →L[ℝ] F) : Prop := ∀ y, ∃ i x, T i x = y

theorem LinearCover.open_stage [Countable ι]
    [∀ i, IsUniformAddGroup (E i)] [∀ i, ContinuousSMul ℝ (E i)]
    [∀ i, LocallyConvexSpace ℝ (E i)] [∀ i, FirstCountableTopology (E i)]
    [∀ i, CompleteSpace (E i)] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    [FirstCountableTopology F] [T2Space F] [BaireSpace F]
    {T : ∀ i, E i →L[ℝ] F} (h : LinearCover T) :
    ∃ i, Function.Surjective (T i) ∧ IsOpenMap (T i) := by
  have hsome : ∃ i, ¬ IsMeagre (range (T i)) := by
    by_contra! hm
    apply not_isMeagre_of_isOpen isOpen_univ ⟨(0 : F), mem_univ _⟩
    exact (isMeagre_iUnion hm).mono fun y _ => mem_iUnion.mpr (h y)
  obtain ⟨i, hi⟩ := hsome
  have hs := surjective_of_range_not_meagre (T i) hi
  exact ⟨i, hs, frechetOpenMapping _ _ (T i) hs⟩

end Langlands.Analysis
