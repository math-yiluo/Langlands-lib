import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Module.Basic

/-! # Subdividing a finite convex hull without adding vertices -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite family of simplices with vertices among the given points,
covering their hull and meeting in common faces. -/
structure IsVertexSubdivision (S : Finset E) (C : Finset (Finset E)) : Prop where
  subset : ∀ s ∈ C, s ⊆ S
  independent : ∀ s ∈ C, LinearIndependent ℝ (fun y : s => ((1 : ℝ), (y : E)))
  cover : convexHull ℝ (S : Set E) = ⋃ s ∈ C, convexHull ℝ (s : Set E)
  meet : ∀ s ∈ C, ∀ t ∈ C, convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
    convexHull ℝ ((s : Set E) ∩ (t : Set E))

namespace HullSubdivision

private theorem lex_max {ι : Type*} [LinearOrder ι] (S : Finset ι)
    (K : Set (ι → ℝ)) (hc : IsCompact K) (hn : K.Nonempty) :
    ∃ w ∈ K, ∀ v ∈ K, ∀ i ∈ S, (∀ j ∈ S, j < i → v j = w j) → v i ≤ w i := by
  induction S using Finset.induction_on_min generalizing K with
  | empty =>
    obtain ⟨w, hw⟩ := hn
    exact ⟨w, hw, by simp⟩
  | insert i s hi ih =>
    obtain ⟨a, ha, he⟩ := hc.exists_isMaxOn hn (continuous_apply i).continuousOn
    obtain ⟨w, ⟨hw, hwi⟩, hm⟩ := ih (K ∩ {v | v i = a i})
      (hc.inter_right (isClosed_eq (continuous_apply i) continuous_const)) ⟨a, ha, rfl⟩
    change w i = a i at hwi
    refine ⟨w, hw, fun v hv j hj hj' => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [hwi]
      exact he hv
    · exact hm v ⟨hv, (hj' i (Finset.mem_insert_self ..) (hi j hj)).trans hwi⟩ j hj
        fun k hk => hj' k (Finset.mem_insert_of_mem hk)

variable [LinearOrder E] (S : Finset E)

/-- No variation preserving mass and barycentre, nonnegative off `s`,
increases the coefficient at the first place where it changes. -/
private def Good (s : Finset E) : Prop :=
  s ⊆ S ∧ ∀ d : E → ℝ, ∑ y ∈ S, d y = 0 → ∑ y ∈ S, d y • y = 0 →
    (∀ y ∈ S, y ∉ s → 0 ≤ d y) → ∀ i ∈ S, (∀ j ∈ S, j < i → d j = 0) → d i ≤ 0

private theorem le_one {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    (hw : ∀ y ∈ s, 0 ≤ w y) (he : ∑ y ∈ s, w y = 1) {y : ι} (hy : y ∈ s) :
    w y ≤ 1 := (Finset.single_le_sum hw hy).trans_eq he

private theorem covers {x : E} (hx : x ∈ convexHull ℝ (S : Set E)) :
    ∃ s, Good S s ∧ x ∈ convexHull ℝ (s : Set E) := by
  let K := Icc (0 : E → ℝ) 1 ∩ {w | ∑ y ∈ S, w y = 1} ∩ {w | ∑ y ∈ S, w y • y = x}
  have hc : IsCompact K := by
    refine (isCompact_Icc.inter_right (isClosed_eq ?_ continuous_const)).inter_right
      (isClosed_eq ?_ continuous_const)
    · exact continuous_finsetSum _ fun i _ => continuous_apply i
    · exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  have hn : K.Nonempty := by
    obtain ⟨w, hw, he, hb⟩ := Finset.mem_convexHull'.mp hx
    refine ⟨fun y => if y ∈ S then w y else 0, ⟨⟨fun y => ?_, fun y => ?_⟩, ?_⟩, ?_⟩
    · change 0 ≤ if y ∈ S then w y else 0
      split <;> [exact hw y ‹_›; exact le_rfl]
    · change (if y ∈ S then w y else 0) ≤ 1
      split <;> [exact le_one hw he ‹_›; exact zero_le_one]
    · exact (Finset.sum_congr rfl fun i hi => ite_eq_left hi).trans he
    · exact (Finset.sum_congr rfl fun i hi => by simp only [hi, ↓reduceIte]).trans hb
  obtain ⟨w, ⟨⟨hw, he⟩, hb⟩, hmax⟩ := lex_max S K hc hn
  change ∑ y ∈ S, w y = 1 at he
  change ∑ y ∈ S, w y • y = x at hb
  let s := S.filter (fun y => 0 < w y)
  have hs : s ⊆ S := Finset.filter_subset _ _
  have hzero (y : E) (hy : y ∈ S) (h : y ∉ s) : w y = 0 :=
    le_antisymm (not_lt.mp fun z => h (Finset.mem_filter.mpr ⟨hy, z⟩)) (hw.1 y)
  refine ⟨s, ⟨hs, ?_⟩, Finset.mem_convexHull'.mpr ⟨w, fun y _ => hw.1 y, ?_, ?_⟩⟩
  · intro d hd hd' hp i hi hz
    have heps : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ y ∈ S, 0 ≤ w y + ε * d y := by
      apply (eventually_all_finset S).mpr
      intro y hy
      by_cases h : y ∈ s
      · have hpos : 0 < w y := (Finset.mem_filter.mp h).2
        have ht : Continuous (fun ε : ℝ => w y + ε * d y) :=
          continuous_const.add (continuous_id.mul continuous_const)
        exact ((ht.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
          (lt_mem_nhds (by simpa using hpos))).mono fun _ he => he.le
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact add_nonneg (hw.1 y) (mul_nonneg (le_of_lt hε) (hp y hy h))
    have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
    obtain ⟨ε, hε, hn⟩ := (hpos.and heps).exists
    let v := fun y => w y + ε * d y
    have hv : ∑ y ∈ S, v y = 1 := by
      simp only [v, Finset.sum_add_distrib, ← Finset.mul_sum, he, hd, mul_zero, add_zero]
    have hv' : ∑ y ∈ S, v y • y = x := by
      simp only [v, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hd', hb,
        smul_zero, add_zero]
    have hvK : (fun y => if y ∈ S then v y else 0) ∈ K := by
      refine ⟨⟨⟨fun y => ?_, fun y => ?_⟩, ?_⟩, ?_⟩
      · change 0 ≤ if y ∈ S then v y else 0
        split <;> [exact hn y ‹_›; exact le_rfl]
      · change (if y ∈ S then v y else 0) ≤ 1
        split <;> [exact le_one hn hv ‹_›; exact zero_le_one]
      · exact (Finset.sum_congr rfl fun j hj => ite_eq_left hj).trans hv
      · exact (Finset.sum_congr rfl fun j hj => by simp only [hj, ↓reduceIte]).trans hv'
    have hle := hmax _ hvK i hi fun j hj hji => by simp [hj, v, hz j hj hji]
    simp only [hi, ↓reduceIte] at hle
    exact nonpos_of_mul_nonpos_right (le_of_add_le_add_left
      (show w i + ε * d i ≤ w i + 0 by rw [add_zero]; exact hle)) hε
  · exact (Finset.sum_subset hs hzero).trans he
  · exact (Finset.sum_subset hs fun y hy h => by rw [hzero y hy h, zero_smul]).trans hb

variable {S} {s t : Finset E}

private theorem Good.rigid (hs : Good S s) (ht : Good S t) (d : E → ℝ)
    (he : ∑ y ∈ S, d y = 0) (hb : ∑ y ∈ S, d y • y = 0)
    (hp : ∀ y ∈ S, y ∉ s → 0 ≤ d y) (hn : ∀ y ∈ S, y ∉ t → d y ≤ 0) :
    ∀ y ∈ S, d y = 0 := by
  intro y hy
  by_contra h
  let u := S.filter fun j => d j ≠ 0
  have hu : u.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hy, h⟩⟩
  let i := u.min' hu
  obtain ⟨hi, hne⟩ := Finset.mem_filter.mp (u.min'_mem hu)
  have hz (j : E) (hj : j ∈ S) (hji : j < i) : d j = 0 := by
    by_contra h'
    exact hji.not_ge (u.min'_le _ (Finset.mem_filter.mpr ⟨hj, h'⟩))
  apply hne
  refine le_antisymm (hs.2 d he hb hp i hi hz) (neg_nonpos.mp ?_)
  exact ht.2 (fun j => -d j) (by rw [Finset.sum_neg_distrib, he, neg_zero])
    (by simp only [neg_smul, Finset.sum_neg_distrib, hb, neg_zero])
    (fun j hj hj' => neg_nonneg.mpr (hn j hj hj')) i hi fun j hj hji => by rw [hz j hj hji, neg_zero]

private theorem Good.independent (hs : Good S s) :
    LinearIndependent ℝ (fun y : s => ((1 : ℝ), (y : E))) := by
  refine Fintype.linearIndependent_iff.mpr fun w hw i => ?_
  let d (j : E) := if hj : j ∈ s then w ⟨j, hj⟩ else 0
  have hz (j : E) (_ : j ∈ S) (hj : j ∉ s) : d j = 0 := by simp [d, hj]
  have h : ∑ j ∈ S, d j • ((1 : ℝ), j) = 0 := by
    rw [← Finset.sum_subset hs.1 (fun j hj hj' => by rw [hz j hj hj', zero_smul]),
      ← Finset.sum_attach, Finset.attach_eq_univ]
    simpa [d] using hw
  have h₁ : ∑ j ∈ S, d j = 0 := by simpa [Prod.fst_sum] using congrArg Prod.fst h
  have h₂ : ∑ j ∈ S, d j • j = 0 := by simpa [Prod.snd_sum] using congrArg Prod.snd h
  have := hs.rigid hs d h₁ h₂ (fun j hj hj' => (hz j hj hj').ge)
    (fun j hj hj' => (hz j hj hj').le) i (hs.1 i.property)
  simpa [d] using this

private theorem weights (hs : s ⊆ S) {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∃ w : E → ℝ, (∀ y, 0 ≤ w y) ∧ (∀ y ∉ s, w y = 0) ∧
      ∑ y ∈ S, w y = 1 ∧ ∑ y ∈ S, w y • y = x := by
  obtain ⟨v, hv, he, hb⟩ := Finset.mem_convexHull'.mp hx
  let w (y : E) := if y ∈ s then v y else 0
  have hz (y : E) (h : y ∉ s) : w y = 0 := by simp [w, h]
  refine ⟨w, fun y => ?_, hz, ?_, ?_⟩
  · unfold w
    split <;> [exact hv y ‹_›; exact le_rfl]
  · rw [← Finset.sum_subset hs (fun y _ h => hz y h)]
    exact (Finset.sum_congr rfl fun i hi => ite_eq_left hi).trans he
  · rw [← Finset.sum_subset hs (fun y _ h => by rw [hz y h, zero_smul])]
    exact (Finset.sum_congr rfl fun i hi => by simp [w, hi]).trans hb

private theorem Good.meet (hs : Good S s) (ht : Good S t) :
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
      convexHull ℝ ((s : Set E) ∩ (t : Set E)) := by
  rintro x ⟨hx, hy⟩
  obtain ⟨w, hw, hw', he, hb⟩ := weights hs.1 hx
  obtain ⟨v, hv, hv', hf, hc⟩ := weights ht.1 hy
  have hd := hs.rigid ht (fun j => v j - w j)
    (by rw [Finset.sum_sub_distrib, hf, he, sub_self])
    (by simp only [sub_smul, Finset.sum_sub_distrib, hc, hb, sub_self])
    (fun j _ hj => by rw [hw' j hj, sub_zero]; exact hv j)
    (fun j _ hj => by rw [hv' j hj, zero_sub]; exact neg_nonpos.mpr (hw j))
  have hst : s ∩ t ⊆ S := Finset.Subset.trans Finset.inter_subset_left hs.1
  have hz (j : E) (hj : j ∈ S) (h : j ∉ s ∩ t) : w j = 0 := by
    by_cases hjs : j ∈ s
    · rw [← sub_eq_zero.mp (hd j hj)]
      exact hv' j fun hjt => h (Finset.mem_inter.mpr ⟨hjs, hjt⟩)
    · exact hw' j hjs
  rw [← Finset.coe_inter]
  exact Finset.mem_convexHull'.mpr ⟨w, fun j _ => hw j, (Finset.sum_subset hst hz).trans he,
    (Finset.sum_subset hst fun j hj h => by rw [hz j hj h, zero_smul]).trans hb⟩

end HullSubdivision

/-- Choose the lexicographically maximal coefficients in each fibre of the
barycentre map. Their supports give a subdivision with the required faces. -/
theorem exists_vertexSubdivision (S : Finset E) : ∃ C, IsVertexSubdivision S C := by
  obtain ⟨lo, _⟩ := exists_wellFoundedLT E
  classical
  let C := S.powerset.filter (HullSubdivision.Good S)
  have good (s) (hs : s ∈ C) := (Finset.mem_filter.mp hs).2
  refine ⟨C, fun s hs => (good s hs).1, fun s hs => (good s hs).independent, ?_,
    fun s hs t ht => (good s hs).meet (good t ht)⟩
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨s, hs, hx⟩ := HullSubdivision.covers S hx
    exact Set.mem_iUnion₂.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs.1, hs⟩, hx⟩
  · exact Set.iUnion₂_subset fun s hs => convexHull_mono (good s hs).1

end Langlands.Endoscopy.Weighted
