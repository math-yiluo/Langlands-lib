import Mathlib.Analysis.Normed.Module.RieszLemma
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.GeometryOfNumbers

/-! # Uniform spanning from packing and large-set differences -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open MeasureTheory MeasureTheory.Measure Set Topology Metric
open scoped Pointwise ENNReal Classical
namespace Langlands.Global.WeilSiegel

variable {Y E : Type*} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [T2Space Y] [LocallyCompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every compact set of mass larger than one has a difference in `L`.
Blichfeldt's theorem gives this for nonzero points of a lattice of covolume one. -/
def HasLargeSetDifferences (μ : Measure Y) (L : Set Y) : Prop :=
  ∀ C : Set Y, IsCompact C → 1 < μ C → ∃ x ∈ C, ∃ y ∈ C, x - y ∈ L

omit [FiniteDimensional ℝ E] in
private theorem separated_multiples {M : Submodule ℝ E} {v : E}
    (hfar : ∀ z ∈ M, 1/2 ≤ ‖v - z‖) {i j : ℕ} {w : E}
    (hw : ‖w‖ < 1/2) (hz : ((i : ℝ) - j) • v + w ∈ M) : i = j := by
  by_contra h
  let r : ℝ := (i : ℝ) - j
  have hr : 1 ≤ ‖r‖ := by
    rw [Real.norm_eq_abs, le_abs]
    rcases lt_or_gt_of_ne h with hij|hji
    · right
      have hx : (i:ℝ) + 1 ≤ j := by exact_mod_cast hij
      unfold r
      linarith
    · left
      have hx : (j:ℝ) + 1 ≤ i := by exact_mod_cast hji
      unfold r
      linarith
  have hne : r ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hr)
  have H := hfar _ (M.smul_mem r⁻¹ hz)
  change 1/2 ≤ ‖v - r⁻¹ • (r • v + w)‖ at H
  rw [smul_add,inv_smul_smul₀ hne,sub_add_cancel_left,norm_neg,norm_smul,norm_inv] at H
  exact hw.not_ge (H.trans (mul_le_of_le_one_left (norm_nonneg w) (inv_le_one_of_one_le₀ hr)))

/-- The compact set is uniform over all sets of differences with a common
packing neighborhood. Only the projected differences have to span. -/
theorem exists_compact_spanning_differences (μ : Measure Y) [μ.IsAddHaarMeasure]
    (p : Y →+ E) (hp : Continuous p) (s : E → Y) (hs : Continuous s) (hps : ∀ x, p (s x) = x)
    {W : Set Y} (hw : W ∈ 𝓝 0) :
    ∃ C : Set Y, IsCompact C ∧ ∀ L : Set Y, HasLargeSetDifferences μ L →
      (∀ x ∈ W, ∀ y ∈ W, x - y ∉ L) → Submodule.span ℝ (p '' (C ∩ L)) = ⊤ := by
  have hsmall : {x : Y | ‖p x‖ < 1/4} ∈ 𝓝 0 :=
    (isOpen_lt hp.norm continuous_const).mem_nhds (by simp)
  obtain ⟨V,hv,hsub,hV⟩ := local_compact_nhds (Filter.inter_mem hw hsmall)
  have hpos := μ.measure_pos_of_mem_nhds hv
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (show 1 / μ V ≠ ⊤ by
    rw [one_div]; exact ENNReal.inv_ne_top.mpr hpos.ne')
  have hn' : 1 < (n:ℝ≥0∞) * μ V :=
    (ENNReal.div_lt_iff (Or.inl hpos.ne') (Or.inl hV.measure_lt_top.ne)).mp hn
  let t (i : Fin n) (v : E) := s ((i.val:ℝ) • v)
  let K := ⋃ i : Fin n, t i '' closedBall (0:E) 1 + V
  have hK : IsCompact K := isCompact_iUnion fun i =>
    ((isCompact_closedBall _ _).image (hs.comp (continuous_const.smul continuous_id))).add hV
  refine ⟨K - K,by rw [← Set.sub_image_prod]; exact (hK.prod hK).image (continuous_fst.sub continuous_snd),?_⟩
  intro L hL hW
  let M := Submodule.span ℝ (p '' ((K - K) ∩ L))
  by_contra hne
  have hm : ∃ x : E, x ∉ M := by
    by_contra! h
    exact hne (top_unique fun x _ => h x)
  obtain ⟨v,_,hv1,hfar⟩ := riesz_lemma_of_lt_one M.closed_of_finiteDimensional hm
    (show (1:ℝ)/2 < 1 by norm_num)
  let Q (i : Fin n) := (t i v) +ᵥ V
  have hQ (i : Fin n) : IsCompact (Q i) := hV.image (continuous_const.add continuous_id)
  have hsep {i j : Fin n} {a b : Y} (ha : a ∈ V) (hb : b ∈ V)
      (he : p ((t i v + a) - (t j v + b)) ∈ M) : i = j := by
    have h1 : ‖p a - p b‖ < 1/2 := (norm_sub_le _ _).trans_lt (by
      have : ‖p a‖ < 1/4 := (hsub ha).2
      have : ‖p b‖ < 1/4 := (hsub hb).2
      linarith)
    apply Fin.ext
    apply separated_multiples hfar h1
    rw [sub_smul, ← add_sub_add_comm]
    simpa only [map_sub,map_add,t,hps] using he
  have hdis : Pairwise (fun i j => Disjoint (Q i) (Q j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,he⟩
    apply hij (hsep ha hb ?_)
    change t j v + b = t i v + a at he
    rw [he, sub_self,map_zero]
    exact M.zero_mem
  have hvol : 1 < μ (⋃ i, Q i) := by
    rw [measure_iUnion hdis (fun i => (hQ i).measurableSet),tsum_fintype]
    simpa only [Q,measure_vadd,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      using hn'
  obtain ⟨x,hx,y,hy,hxy⟩ := hL _ (isCompact_iUnion hQ) hvol
  have hinc : (⋃ i, Q i) ⊆ K := by
    refine iUnion_mono fun i => ?_
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨_,⟨v,by simp [hv1],rfl⟩,a,ha,rfl⟩
  have hz : p (x-y) ∈ M := Submodule.subset_span
    ⟨_,⟨Set.sub_mem_sub (hinc hx) (hinc hy),hxy⟩,rfl⟩
  obtain ⟨i,a,ha,rfl⟩ := mem_iUnion.mp hx
  obtain ⟨j,b,hb,rfl⟩ := mem_iUnion.mp hy
  have h := hsep (i := i) (j := j) ha hb hz
  subst j
  change t i v + a - (t i v + b) ∈ L at hxy
  rw [add_sub_add_left_eq_sub] at hxy
  exact hW a (hsub ha).1 b (hsub hb).1 hxy

end Langlands.Global.WeilSiegel
