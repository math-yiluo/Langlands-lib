import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Convex.Hull

/-! # Volumes of polytopes of parabolic heights -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson.Chambers

open Finset MeasureTheory
open scoped Pointwise
variable {ι : Type*} [DecidableEq ι]

/-- The parabolic height vector of an ordering, specified on `s` only.
The height of a final segment is the sum of its coordinates. -/
def IsVertex (h : Finset ι → ℝ) (s : Finset ι) (v : ι → ℝ) : Prop :=
  s = ∅ ∨ ∃ i, ∃ _hi : i ∈ s, v i = h s - h (s.erase i) ∧ IsVertex h (s.erase i) v
termination_by s.card
decreasing_by exact card_erase_lt_of_mem _hi

variable [Fintype ι]

/-- Coordinates on a hyperplane of fixed total, omitting one coordinate. -/
def dropCoord (o : ι) (v : ι → ℝ) : {i : ι // i ≠ o} → ℝ := fun i => v i.val

def heightHull (o : ι) (h : Finset ι → ℝ) : Set ({i : ι // i ≠ o} → ℝ) :=
  convexHull ℝ (dropCoord o '' {v | IsVertex h univ v})

def heightVolume (o : ι) (h : Finset ι → ℝ) : ℝ := volume.real (heightHull o h)

variable {h g : Finset ι → ℝ} {v : ι → ℝ}

omit [Fintype ι] in
private theorem IsVertex.coord {s : Finset ι} (hv : IsVertex h s v) {i : ι} (hi : i ∈ s) :
    ∃ u : Finset ι, v i = h u - h (u.erase i) := by
  rw [IsVertex] at hv
  obtain rfl | ⟨j,hj,he,hv⟩ := hv
  · simp at hi
  by_cases hji : i = j
  · subst i; exact ⟨s, he⟩
  exact IsVertex.coord hv (mem_erase.mpr ⟨hji,hi⟩)
termination_by s.card
decreasing_by exact card_erase_lt_of_mem hj

theorem isCompact_heightHull (o : ι) (h : Finset ι → ℝ) : IsCompact (heightHull o h) := by
  have hf : {v | IsVertex h univ v}.Finite := by
    refine (Set.finite_range (fun u : ι → Finset ι => fun i => h (u i) - h ((u i).erase i))).subset ?_
    intro v hv
    choose u hu using fun i => IsVertex.coord hv (mem_univ i)
    exact ⟨u, funext fun i => (hu i).symm⟩
  exact (hf.image (dropCoord o)).isCompact_convexHull ℝ

omit [Fintype ι] in
private theorem translate_vertex (a : ι → ℝ) (ha : ∀ s, g s = h s + ∑ i ∈ s, a i)
    (s : Finset ι) : IsVertex g s (a + v) ↔ IsVertex h s v := by
  conv_lhs => rw [IsVertex]
  conv_rhs => rw [IsVertex]
  apply or_congr_right
  refine exists_congr fun i => exists_congr fun hi => ?_
  rw [translate_vertex a ha (s.erase i), Pi.add_apply, ha s, ha (s.erase i), sum_erase_eq_sub hi]
  exact and_congr (by constructor <;> intro he <;> linarith) Iff.rfl
termination_by s.card
decreasing_by exact card_erase_lt_of_mem hi

/-- A modular change of the height function translates the entire polytope. -/
theorem heightVolume_translate (o : ι) (a : ι → ℝ) (ha : ∀ s, g s = h s + ∑ i ∈ s, a i) :
    heightVolume o g = heightVolume o h := by
  have he : dropCoord o '' {v | IsVertex g univ v} =
      dropCoord o a +ᵥ (dropCoord o '' {v | IsVertex h univ v}) := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv' : IsVertex h univ (v - a) := (translate_vertex a ha univ).mp (by
        rw [add_sub_cancel]; exact hv)
      refine ⟨dropCoord o (v - a), ⟨_, hv', rfl⟩, ?_⟩
      change dropCoord o (a + (v - a)) = _
      rw [add_sub_cancel]
    · rintro ⟨_, ⟨v,hv,rfl⟩, rfl⟩
      exact ⟨a + v, (translate_vertex a ha univ).mpr hv, rfl⟩
  unfold heightVolume heightHull Measure.real
  rw [he, convexHull_vadd, measure_vadd]

omit [Fintype ι] in
private theorem IsVertex.sum_on_part {s p : Finset ι} (hv : IsVertex h s v) (h0 : h ∅ = 0)
    (hp : ∀ u, h u = h (u ∩ p) + h (u \ p)) : ∑ i ∈ s ∩ p, v i = h (s ∩ p) := by
  rw [IsVertex] at hv
  obtain rfl | ⟨i,hi,he,hv⟩ := hv
  · simp [h0]
  have ih := IsVertex.sum_on_part hv h0 hp
  rw [erase_inter] at ih
  by_cases hi' : i ∈ p
  · have hd : s.erase i \ p = s \ p := by ext j; simp; grind
    have hx := hp (s.erase i)
    rw [hd, erase_inter] at hx
    rw [sum_erase_eq_sub (mem_inter.mpr ⟨hi,hi'⟩)] at ih
    linarith [hp s]
  · rw [erase_eq_of_notMem (fun e => hi' (mem_inter.mp e).2)] at ih
    exact ih
termination_by s.card
decreasing_by exact card_erase_lt_of_mem hi

/-- A nontrivial partition across which the heights add forces the projected
height polytope into a proper affine hyperplane. -/
theorem heightVolume_zero_of_split (o : ι) (p : Finset ι) (hne : p.Nonempty) (ho : o ∉ p)
    (h0 : h ∅ = 0) (hp : ∀ u, h u = h (u ∩ p) + h (u \ p)) : heightVolume o h = 0 := by
  let E := {i : ι // i ≠ o} → ℝ
  let j : p → {i : ι // i ≠ o} := fun i => ⟨i.val, fun he => ho (he ▸ i.property)⟩
  let A : AffineSubspace ℝ E := {
    carrier := {x | ∑ i : p, x (j i) = h p}
    smul_vsub_vadd_mem' := by
      intro c x y z hx hy hz
      change ∑ i : p, (c * (x (j i) - y (j i)) + z (j i)) = h p
      rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, show ∑ i : p, x (j i) = h p from hx,
        show ∑ i : p, y (j i) = h p from hy, sub_self, mul_zero, zero_add]
      exact hz }
  have hA : A ≠ ⊤ := by
    intro he
    have hconst (c : ℝ) : (p.card : ℝ) * c = h p := by
      have hx : (fun _ => c) ∈ A := by rw [he]; trivial
      change ∑ _ : p, c = h p at hx
      simpa using hx
    have hc : 0 < (p.card : ℝ) := by exact_mod_cast card_pos.mpr hne
    linarith [hconst 0, hconst 1]
  have hs : heightHull o h ⊆ (A : Set E) := by
    refine convexHull_min ?_ A.convex
    rintro _ ⟨v,hv,rfl⟩
    change ∑ i : p, v i.val = h p
    exact (sum_attach p v).trans (by simpa using IsVertex.sum_on_part hv h0 hp)
  unfold heightVolume Measure.real
  rw [measure_mono_null hs (Measure.addHaar_affineSubspace volume A hA), ENNReal.toReal_zero]

end Langlands.KazhdanPatterson.Chambers
