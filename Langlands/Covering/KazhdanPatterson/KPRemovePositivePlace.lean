import Langlands.Covering.KazhdanPatterson.KPTracePlaceTwist
import Langlands.Covering.KazhdanPatterson.KPTracePositivePair
import Langlands.Covering.KazhdanPatterson.KPTraceProductNorm

/-! # Removing a place with a positive matching pair -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Langlands.KazhdanPatterson.KPTracePlace
open Finset
open scoped ComplexOrder

/-- Count the fibres over tuples of actual trace functions, including repeated indices. -/
private theorem single_index {V S : Type} [Fintype V] [Fintype S] {X : V → Type}
    (R : ∀ v, S → X v → ℂ) (L : ∀ v, X v → ℂ) (hnorm : ∀ v, KPTraceRangeNorm (R v) (L v))
    (h : ∀ x : ∀ v, X v, ∑ a, ∏ v, R v a (x v) = ∏ v, L v (x v)) :
    ∃ i : S, (∀ j : S, j = i) ∧ (∀ v, ∃ t, L v t ≠ 0) ∧
      ∀ v t, ‖R v i t‖ = ‖L v t‖ := by
  classical
  let I := fun v => Set.range (R v)
  let : ∀ v, Fintype (I v) := fun v => Fintype.ofFinite _
  let T := fun v (b : I v) => b.val
  let p := fun (a : S) (v : V) => Set.rangeFactorization (R v) a
  let m := fun i : ∀ v, I v => #{a | p a = i}
  have hb (x : ∀ v, X v) : ∏ v, L v (x v) = ∑ i, (m i : ℂ) * ∏ v, T v (i v) (x v) := by
    rw [← h]
    have he := sum_fiberwise' univ p (fun i => ∏ v, T v (i v) (x v))
    simp only [sum_const, nsmul_eq_mul] at he
    exact he.symm
  have hn (v : V) : ∃ t, L v t ≠ 0 := by
    by_contra! hz
    have hh := hnorm v (fun _ => 0) (fun x => by simp [hz])
    simp at hh
  obtain ⟨b,hb',huniq,z,_,hz,he⟩ := kpTraceProductIsolation T L m hn (fun v => hnorm v) hb
  obtain ⟨i,hi,hu⟩ := Finset.card_eq_one_iff_existsUnique.mp hb'
  have hp (j : S) : p j = b := by
    by_contra hne
    have hh : 0 < m (p j) := Finset.card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    exact hh.ne' (huniq _ hne)
  refine ⟨i,fun j => hu j (mem_filter.mpr ⟨mem_univ _,hp j⟩),hn,?_⟩
  intro v t
  change ‖T v (p i v) t‖ = _
  rw [hp i, ← he v t, norm_mul, hz, one_mul]

/-- A scalar-compatible term realizes the whole product on all matching tests.
The individual trace norms agree on the star tests. -/
theorem Comparison.single {r n : ℕ} [NeZero n] {c : ℤ} {V ι : Type} [Fintype V]
    {P : V → KPTracePlace r n c} {a : ι → ∀ v, (P v).Term} (h : Comparison P a) :
    ∃ i : ι, (∀ v, (P v).Compatible (a i v) ∧ (P v).Discrete (a i v)) ∧
      (∀ v, ∃ t : (P v).Star, (P v).linear t.val ≠ 0) ∧
      (∀ v (t : (P v).Star), ‖(P v).cover (a i v) t.val‖ = ‖(P v).linear t.val‖) ∧
      ∀ x : ∀ v, (P v).Test, (∀ v, (P v).Matches (x v)) →
        ∏ v, (P v).cover (a i v) (x v) = ∏ v, (P v).linear (x v) := by
  classical
  obtain ⟨s,hs,hc⟩ := scalarProjection _ a h
  let b := fun i : s => a i.val
  obtain ⟨fs,hd⟩ := Comparison.discrete _ b hc
  let := Fintype.ofFinite s
  obtain ⟨i,huni,hn,he⟩ := single_index (fun v j (t : (P v).Star) => (P v).cover (b j v) t.val)
    (fun v t => (P v).linear t.val) (fun v => (P v).rangeNormCompatible (fun j => b j v)
      (fun j => hs j.val j.property v) (fun j => hd j v)) (Comparison.star P b hc)
  refine ⟨i.val,fun v => ⟨hs i.val i.property v,hd i v⟩,hn,he,?_⟩
  intro x hx
  have hh := (hasSum_fintype _).unique (hc x hx)
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => (hj (huni j)).elim)] at hh
  exact hh

private theorem nonneg_eq {z w : ℂ} (hz : 0 ≤ z) (hw : 0 ≤ w) (he : ‖z‖ = ‖w‖) : z = w := by
  apply Complex.ext
  · rw [Complex.re_eq_norm.mpr hz,Complex.re_eq_norm.mpr hw,he]
  · exact (Complex.le_def.mp hz).2.symm.trans (Complex.le_def.mp hw).2

def RemovePositivePlaceStatement : Prop :=
  ∀ {r n : ℕ} [NeZero n] {c : ℤ} {V ι : Type} [Fintype V] (P : Option V → KPTracePlace r n c)
    (a : ι → ∀ v, (P v).Term), (P none).HasPositivePair → Comparison P a →
    ∃ i : ι, Comparison (fun v => P (some v)) (fun _ : Unit => fun v => a i (some v))

theorem removePositivePlace : RemovePositivePlaceStatement := by
  intro r n _ c V ι _ P a hp h
  obtain ⟨i,_,hn,he,hh⟩ := h.single
  obtain ⟨t,ht,hl,hc⟩ := hp
  have hprod (x : ∀ v, (P (some v)).Test) (hx : ∀ v, (P (some v)).Matches (x v)) :
      (P none).cover (a i none) t * (∏ v, (P (some v)).cover (a i (some v)) (x v)) =
        (P none).linear t * ∏ v, (P (some v)).linear (x v) := by
    let y : ∀ v, (P v).Test
      | none => t
      | some v => x v
    have hy := hh y (by rintro (_ | v); exact ht; exact hx v)
    simp only [Fintype.prod_option] at hy
    exact hy
  choose u hu using hn
  have heq : (P none).cover (a i none) t = (P none).linear t := by
    apply nonneg_eq (hc _) hl.le
    have hx := congrArg norm (hprod (fun v => (u (some v)).val)
      (fun v => (P (some v)).matches_star _))
    simp only [norm_mul,norm_prod,he] at hx
    exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr (fun v _ => norm_ne_zero_iff.mpr (hu (some v)))) hx
  refine ⟨i,?_⟩
  intro x hx
  have hh' := hprod x hx
  rw [heq] at hh'
  have hf := mul_left_cancel₀ hl.ne' hh'
  rw [← hf]
  simp

#check RemovePositivePlaceStatement
end Langlands.KazhdanPatterson.KPTracePlace
