import Langlands.Group.RelativeWeylSolomonProof
import Langlands.Group.RelativeWeylAssociatedIndexing
import Langlands.Group.RelativeWeylIndexingInversion
import Langlands.Group.RelativeWeylLongestProof
import Langlands.Representation.Aubert.Twisted.IndexTwoCharacter
import Langlands.Group.RelativeWeylJacquetWeighted

/-! # Cancellation of fixed Weyl cells over stable faces -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.ComponentEuler
open Langlands.Aubert.Twisted Langlands.Group.RelativeWeylIndexing Classical
universe i w
variable {ι : Type i} [LinearOrder ι] {a : Equiv.Perm ι}

namespace FixedWeyl

omit [LinearOrder ι] in
theorem stable_iff (ha : Function.Involutive a) (s : Finset ι) :
    s.map a.toEmbedding = s ↔ ∀ i, a i ∈ s ↔ i ∈ s := by
  have h (i : ι) : i ∈ s.map a.toEmbedding ↔ a i ∈ s := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩
      simpa only [Equiv.coe_toEmbedding, ha j] using hj
    · exact fun hi => ⟨a i, hi, ha i⟩
  exact ⟨fun hs i => (h i).symm.trans (by rw [hs]),
    fun hs => Finset.ext fun i => (h i).trans (hs i)⟩

theorem count_union {s t : Finset ι} (hd : Disjoint s t) :
    orbitCount a (s ∪ t) = orbitCount a s + orbitCount a t := by
  unfold orbitCount
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

theorem count_pair (ha : Function.Involutive a) (i : ι) : orbitCount a {i, a i} = 1 := by
  unfold orbitCount
  rcases lt_trichotomy i (a i) with h | h | h
  · simp [Finset.filter_insert, Finset.filter_singleton, ha i, h.le, h.not_ge]
  · simp [Finset.filter_singleton, ← h]
  · simp [Finset.filter_insert, Finset.filter_singleton, ha i, h.le, h.not_ge]

variable [Fintype ι]

/-- A cell contribution independent of the removal of one orbit cancels
in the alternating sum over stable faces. -/
theorem cancel_pair (ha : Function.Involutive a) (i : ι) (g : Finset ι → ℂ)
    (hg : ∀ s, g (s ∪ {i, a i}) = g s) :
    (∑ s ∈ Finset.univ.filter (fun s : Finset ι => s.map a.toEmbedding = s),
      (-1 : ℂ) ^ orbitCount a s * g s) = 0 := by
  let u : Finset ι := {i, a i}
  let T := Finset.univ.filter (fun s : Finset ι => s.map a.toEmbedding = s)
  let f (s : Finset ι) := (-1 : ℂ) ^ orbitCount a s * g s
  have hs (s : Finset ι) : s ∈ T ↔ ∀ j, a j ∈ s ↔ j ∈ s := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, stable_iff ha]
  have hu (j : ι) : a j ∈ u ↔ j ∈ u := by
    have he : a j = i ↔ j = a i := ⟨fun h => (ha j).symm.trans (congrArg a h),
      fun h => h.symm ▸ ha i⟩
    simp only [u, Finset.mem_insert, Finset.mem_singleton, he, a.injective.eq_iff, or_comm]
  have hd {s : Finset ι} (h : s ∈ T) (hn : i ∉ s) : Disjoint s u := by
    refine Finset.disjoint_left.mpr fun j hj hj' => ?_
    rcases Finset.mem_insert.mp hj' with rfl | h'
    · exact hn hj
    · rw [Finset.mem_singleton.mp h'] at hj
      exact hn (((hs s).mp h i).mp hj)
  have hi : i ∈ u := Finset.mem_insert_self _ _
  have eq : (∑ s ∈ T.filter (fun s => i ∉ s), f s) =
      ∑ s ∈ T.filter (fun s => i ∈ s), -f s := by
    refine Finset.sum_bij (fun s _ => s ∪ u) ?_ ?_ ?_ ?_
    · intro s h
      refine Finset.mem_filter.mpr ⟨(hs _).mpr fun j => ?_, Finset.mem_union_right _ hi⟩
      rw [Finset.mem_union, Finset.mem_union, hu, (hs s).mp (Finset.mem_filter.mp h).1]
    · intro s h t k he
      obtain ⟨hs', hn⟩ := Finset.mem_filter.mp h
      obtain ⟨ht', hm⟩ := Finset.mem_filter.mp k
      have hh := congrArg (fun x => x \ u) he
      simpa only [Finset.union_sdiff_right, Finset.sdiff_eq_self_of_disjoint (hd hs' hn),
        Finset.sdiff_eq_self_of_disjoint (hd ht' hm)] using hh
    · intro s h
      obtain ⟨h', hi'⟩ := Finset.mem_filter.mp h
      have hu' : u ⊆ s := Finset.insert_subset hi'
        (Finset.singleton_subset_iff.mpr (((hs s).mp h' i).mpr hi'))
      refine ⟨s \ u, Finset.mem_filter.mpr ⟨(hs _).mpr fun j => ?_, ?_⟩,
        Finset.sdiff_union_of_subset hu'⟩
      · rw [Finset.mem_sdiff, Finset.mem_sdiff, hu, (hs s).mp h']
      · exact fun h'' => (Finset.mem_sdiff.mp h'').2 hi
    · intro s h
      obtain ⟨h', hn⟩ := Finset.mem_filter.mp h
      have hc : orbitCount a u = 1 := count_pair ha i
      simp only [f, count_union (hd h' hn), hc, pow_succ, show g (s ∪ u) = g s from hg s]
      ring
  change ∑ s ∈ T, f s = 0
  rw [← Finset.sum_filter_add_sum_filter_not T (fun s => i ∈ s), eq, Finset.sum_neg_distrib,
    add_neg_cancel]

variable {W : Type w} [Group W] {M : CoxeterMatrix ι} (cs : CoxeterSystem M W)
    (J : Finset ι)

/-- A length preserving permutation of the simple generators fixing the
inducing subset. -/
structure Diagram (a : Equiv.Perm ι) (θ : MulAut W) : Prop where
  involutive : Function.Involutive a
  simple : ∀ i, θ (cs.simple i) = cs.simple (a i)
  length : ∀ w, cs.length (θ w) = cs.length w
  stable : J.map a.toEmbedding = J

variable {cs J} {θ : MulAut W} (h : Diagram cs J a θ) {w : W} [Fintype W]

include h in
theorem free_pair (hw : θ w = w) (hm : IsMinimal cs J ∅ w) (hn : w ≠ longestRep cs J) :
    ∃ i, ∀ k ∈ ({i, a i} : Finset ι), k ∈ positiveSimpleSet cs w ∧
      ∀ j ∈ J, w * cs.simple k * w⁻¹ ≠ cs.simple j := by
  have bad := mt (longestSurvivor_proof cs J w hm).mp hn
  unfold MapsIntoSimple at bad
  push Not at bad
  obtain ⟨i, hi, hb⟩ := bad
  refine ⟨i, fun k hk => ?_⟩
  rcases Finset.mem_insert.mp hk with rfl | hk
  · exact ⟨hi, hb⟩
  rw [Finset.mem_singleton.mp hk]
  constructor
  · rw [mem_positiveSimpleSet] at hi ⊢
    simpa only [map_mul, h.simple, hw] using
      (show cs.length w < cs.length (θ (w * cs.simple i)) by rw [h.length]; exact hi)
  · intro j hj he
    have he' := congrArg θ he
    rw [map_mul, map_mul, map_inv, hw, h.simple, h.involutive i, h.simple] at he'
    exact hb _ (((stable_iff h.involutive J).mp h.stable j).mpr hj) he'

include h in
theorem cancel_nonlongest (hw : θ w = w) (hm : IsMinimal cs J ∅ w)
    (hn : w ≠ longestRep cs J) (F : Finset ι → ℂ) :
    (∑ s ∈ Finset.univ.filter (fun s : Finset ι => s.map a.toEmbedding = s),
      (-1 : ℂ) ^ orbitCount a s *
        (if w ∈ minimalReps cs J sᶜ then F (simpleImage cs w sᶜ ∩ J) else 0)) = 0 := by
  obtain ⟨i, hi⟩ := free_pair h hw hm hn
  refine cancel_pair h.involutive i _ (fun s => ?_)
  have hmin : w ∈ minimalReps cs J (s ∪ {i, a i})ᶜ ↔ w ∈ minimalReps cs J sᶜ := by
    rw [mem_minimalReps, mem_minimalReps,
      isMinimal_iff_right_subset_positiveSimpleSet cs J (s ∪ {i, a i})ᶜ w,
      isMinimal_iff_right_subset_positiveSimpleSet cs J sᶜ w, and_iff_right hm, and_iff_right hm]
    constructor
    · intro hs k hk
      by_cases h' : k ∈ ({i, a i} : Finset ι)
      · exact (hi k h').1
      exact hs (Finset.mem_compl.mpr (by
        rw [Finset.mem_union]
        exact not_or.mpr ⟨Finset.mem_compl.mp hk, h'⟩))
    · exact fun hs k hk => hs (Finset.mem_compl.mpr (fun h' =>
        Finset.mem_compl.mp hk (Finset.mem_union_left _ h')))
  have he : simpleImage cs w (s ∪ {i, a i})ᶜ ∩ J = simpleImage cs w sᶜ ∩ J := by
    ext j
    simp only [simpleImage, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_compl, Finset.mem_union, not_or]
    constructor
    · rintro ⟨⟨k, ⟨hk, _⟩, he⟩, hj⟩
      exact ⟨⟨k, hk, he⟩, hj⟩
    · rintro ⟨⟨k, hk, he⟩, hj⟩
      exact ⟨⟨k, ⟨hk, fun h' => (hi k h').2 j hj he⟩, he⟩, hj⟩
  simp only [hmin, he]

omit [LinearOrder ι] [Fintype ι] [Fintype W] in
include h in
theorem Diagram.minimal {s : Finset ι} (hs : s.map a.toEmbedding = s) (hw : IsMinimal cs J s w) :
    IsMinimal cs J s (θ w) := by
  rw [minimalityLengthCriterion_proof cs] at hw ⊢
  constructor
  · intro i hi
    have he := hw.1 (a i) (((stable_iff h.involutive J).mp h.stable i).mpr hi)
    rw [← h.length (cs.simple (a i) * w), map_mul, h.simple, h.involutive i] at he
    rw [h.length]
    exact he
  · intro i hi
    have he := hw.2 (a i) (((stable_iff h.involutive s).mp hs i).mpr hi)
    rw [← h.length (w * cs.simple (a i)), map_mul, h.simple, h.involutive i] at he
    rw [h.length]
    exact he

omit [LinearOrder ι] [Fintype ι] in
include h in
theorem Diagram.longest : θ (longestRep cs J) = longestRep cs J := by
  apply longestRepresentativeUnique_proof cs J
  · rw [mem_minimalReps]
    exact h.minimal (by simp) ((mem_minimalReps _ _ _ _).mp (longestRep_mem cs J))
  · intro x hx
    rw [h.length]
    exact length_le_longestRep cs J hx

variable (cs θ J) in
/-- The fixed minimal representatives for a face indexed by removed roots. -/
def representatives (s : Finset ι) : Finset W :=
  (minimalReps cs J sᶜ).filter fun w => θ w = w

variable (cs J) in
/-- Roots removed to obtain the standard Levi associated to the inducing subset. -/
def cut : Finset ι := (associatedSubset cs J)ᶜ

variable (cs J) in
theorem longest_mem (s : Finset ι) :
    longestRep cs J ∈ minimalReps cs J sᶜ ↔ cut cs J ⊆ s := by
  have hm := (mem_minimalReps _ _ _ _).mp (longestRep_mem cs J)
  rw [mem_minimalReps, isMinimal_iff_right_subset_positiveSimpleSet, and_iff_right hm,
    positiveSimpleSet_longestRep, cut]
  constructor
  · intro hs i hi
    by_contra hn
    exact Finset.mem_compl.mp hi (hs (Finset.mem_compl.mpr hn))
  · intro hs i hi
    by_contra hn
    exact Finset.mem_compl.mp hi (hs (Finset.mem_compl.mpr hn))

include h in
theorem Diagram.cut_stable : (cut cs J).map a.toEmbedding = cut cs J := by
  rw [cut, ← positiveSimpleSet_longestRep, stable_iff h.involutive]
  intro i
  have he : cs.length (longestRep cs J * cs.simple (a i)) =
      cs.length (longestRep cs J * cs.simple i) := by
    rw [← h.length (longestRep cs J * cs.simple i), map_mul, h.longest, h.simple]
  rw [Finset.mem_compl, Finset.mem_compl, mem_positiveSimpleSet, mem_positiveSimpleSet, he]

include h in
/-- The fixed-cell alternating sum for the original Weyl group is supported
on the longest representative and the faces containing the associated cut. -/
theorem alternating_sum (F : W → Finset ι → ℂ) :
    (∑ s ∈ Finset.univ.filter (fun s : Finset ι => s.map a.toEmbedding = s),
      (-1 : ℂ) ^ orbitCount a s *
        ∑ w ∈ representatives cs J θ s, F w (simpleImage cs w sᶜ ∩ J)) =
    ∑ s ∈ (Finset.univ.filter (fun s : Finset ι => s.map a.toEmbedding = s)).filter
        (fun s => cut cs J ⊆ s),
      (-1 : ℂ) ^ orbitCount a s *
        F (longestRep cs J) (simpleImage cs (longestRep cs J) sᶜ ∩ J) := by
  let T := Finset.univ.filter (fun w : W => θ w = w)
  have expand (s : Finset ι) :
      (∑ w ∈ representatives cs J θ s, F w (simpleImage cs w sᶜ ∩ J)) =
        ∑ w ∈ T, if w ∈ minimalReps cs J sᶜ then F w (simpleImage cs w sᶜ ∩ J) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext w
    simp only [representatives, T, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  simp_rw [expand, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem (longestRep cs J)
    (show longestRep cs J ∈ T from Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.longest⟩)]
  · conv => rhs; rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ => by simp only [longest_mem, mul_ite, mul_zero]
  · intro w hw hn
    by_cases hm : IsMinimal cs J ∅ w
    · exact cancel_nonlongest h (Finset.mem_filter.mp hw).2 hm hn (F w)
    · refine Finset.sum_eq_zero (fun s _ => ?_)
      have hf : w ∉ minimalReps cs J sᶜ :=
        fun hh => hm (((isMinimal_iff_right_subset_positiveSimpleSet cs J sᶜ w).mp
          ((mem_minimalReps _ _ _ _).mp hh)).1)
      rw [ite_eq_right hf, mul_zero]

end FixedWeyl
end Langlands.Endoscopy.CoTempered.ComponentEuler
