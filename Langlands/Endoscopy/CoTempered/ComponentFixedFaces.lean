import Langlands.Endoscopy.CoTempered.ComponentFixedWeyl
import Langlands.Endoscopy.CoTempered.ComponentExtensionTerms

/-! # Stable faces of the longest fixed Weyl cell -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.ComponentEuler.FixedWeyl
open Langlands.Aubert.Twisted Langlands.Group.RelativeWeylIndexing Classical
universe i j w
variable {ι : Type i} {κ : Type j} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]
  {a : Equiv.Perm ι} {b : Equiv.Perm κ}
  {W : Type w} [Group W] [Fintype W] {M : CoxeterMatrix ι} (cs : CoxeterSystem M W)
  (J : Finset ι) {θ : MulAut W} (e : κ ≃ ↥(associatedSubset cs J))

/-- Include the simple roots of the associated Levi in the ambient roots. -/
def inclusion : κ ↪ ι := e.toEmbedding.trans (Function.Embedding.subtype _)

/-- Removing a Levi face in addition to the associated cut. -/
def face (t : Finset κ) : Finset ι := cut cs J ∪ t.map (inclusion cs J e)

/-- The retained simple roots in the inducing subset, after conjugation
by the longest representative. -/
def label (t : Finset κ) : Finset ι :=
  tᶜ.map ((e.trans (associatedSimpleEquiv cs J)).toEmbedding.trans
    (Function.Embedding.subtype (· ∈ J)))

/-- Recover a removed Levi face from the retained roots in the inducing subset. -/
def unlabel (l : Finset ι) : Finset κ :=
  Finset.univ.filter fun k => (associatedSimpleEquiv cs J (e k)).val ∉ l

theorem unlabel_label (t : Finset κ) : unlabel cs J e (label cs J e t) = t := by
  let f := (e.trans (associatedSimpleEquiv cs J)).toEmbedding.trans
    (Function.Embedding.subtype (· ∈ J))
  ext k
  rw [unlabel, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  change f k ∉ tᶜ.map f ↔ _
  rw [Finset.mem_map', Finset.mem_compl, not_not]

omit [Fintype κ] [LinearOrder κ] in
theorem outside_cut (k : κ) : inclusion cs J e k ∉ cut cs J :=
  fun h => Finset.mem_compl.mp h (e k).property

omit [Fintype κ] [LinearOrder κ] in
theorem exists_inclusion {x : ι} (hx : x ∉ cut cs J) : ∃ k, inclusion cs J e k = x := by
  have h : x ∈ associatedSubset cs J := by simpa only [cut, Finset.mem_compl, not_not] using hx
  obtain ⟨k, hk⟩ := e.surjective ⟨x, h⟩
  exact ⟨k, congrArg Subtype.val hk⟩

omit [Fintype κ] [LinearOrder κ] in
theorem mem_face (k : κ) (t : Finset κ) : inclusion cs J e k ∈ face cs J e t ↔ k ∈ t := by
  rw [face, Finset.mem_union, or_iff_right (outside_cut cs J e k), Finset.mem_map']

omit [Fintype κ] [LinearOrder κ] in
theorem face_injective : Function.Injective (face cs J e) := by
  intro s t h
  exact Finset.ext fun k => by rw [← mem_face cs J e k s, h, mem_face]

omit [LinearOrder κ] in
theorem face_range {s : Finset ι} (hs : cut cs J ⊆ s) : ∃ t, face cs J e t = s := by
  refine ⟨Finset.univ.filter (fun k => inclusion cs J e k ∈ s), ?_⟩
  ext x
  by_cases hx : x ∈ cut cs J
  · exact iff_of_true (Finset.mem_union_left _ hx) (hs hx)
  obtain ⟨k, rfl⟩ := exists_inclusion cs J e hx
  rw [mem_face, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

theorem face_compl (t : Finset κ) : (face cs J e t)ᶜ = tᶜ.map (inclusion cs J e) := by
  ext x
  rw [Finset.mem_compl]
  by_cases hx : x ∈ cut cs J
  · refine iff_of_false (fun h => h (Finset.mem_union_left _ hx)) ?_
    intro hm
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hm
    exact outside_cut cs J e k hx
  obtain ⟨k, rfl⟩ := exists_inclusion cs J e hx
  rw [mem_face, Finset.mem_map', Finset.mem_compl]

theorem image_face (t : Finset κ) :
    simpleImage cs (longestRep cs J) (face cs J e t)ᶜ ∩ J = label cs J e t := by
  have h := simpleImage_associatedFinsetEquiv cs J (tᶜ.map e.toEmbedding)
  rw [associatedFinsetEquiv, Equiv.finsetCongr_apply, Finset.map_map, Finset.map_map,
    Finset.map_map] at h
  rw [face_compl, inclusion, h, Finset.inter_eq_left.mpr]
  · rfl
  · intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hx
    exact (associatedSimpleEquiv cs J (e k)).property

variable {cs J} (h : Diagram cs J a θ) (hb : Function.Involutive b)
  (he : ∀ k, inclusion cs J e (b k) = a (inclusion cs J e k))

omit [Fintype κ] [LinearOrder κ] in
include h he in
theorem face_stable_iff (t : Finset κ) :
    (face cs J e t).map a.toEmbedding = face cs J e t ↔ t.map b.toEmbedding = t := by
  rw [show (face cs J e t).map a.toEmbedding = face cs J e (t.map b.toEmbedding) by
    rw [face, Finset.map_union, h.cut_stable, ← map_action _ _ _ he, face]]
  exact (face_injective cs J e).eq_iff

omit [Fintype κ] in
include h he hb in
theorem count_face (t : Finset κ) (ht : t.map b.toEmbedding = t) :
    orbitCount a (face cs J e t) = orbitCount a (cut cs J) + orbitCount b t := by
  rw [face, count_union, orbitCount_map _ _ _ h.involutive hb he t ht]
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hx'
  exact outside_cut cs J e k hx

include h he hb in
/-- After cancellation the scalar in the alternating sum is the Euler
sign of the cut times its orientation. -/
theorem levi_sum (F : W → Finset ι → ℂ) :
    (∑ s ∈ Finset.univ.filter (fun s : Finset ι => s.map a.toEmbedding = s),
      (-1 : ℂ) ^ orbitCount a s *
        ∑ w ∈ representatives cs J θ s, F w (simpleImage cs w sᶜ ∩ J)) =
    ((-1 : ℂ) ^ (cut cs J).card * orientationSign a (cut cs J)) *
      ∑ t ∈ Finset.univ.filter (fun t : Finset κ => t.map b.toEmbedding = t),
        (-1 : ℂ) ^ orbitCount b t * F (longestRep cs J) (label cs J e t) := by
  rw [alternating_sum h, neg_one_pow_card_mul_orientationSign a h.involutive _ h.cut_stable,
    Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun t _ => face cs J e t) ?_ ?_ ?_ ?_
  · intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (face_stable_iff e h he t).mpr (Finset.mem_filter.mp ht).2⟩, Finset.subset_union_left⟩
  · exact fun _ _ _ _ hf => face_injective cs J e hf
  · intro s hs
    obtain ⟨hs, hsub⟩ := Finset.mem_filter.mp hs
    obtain ⟨t, rfl⟩ := face_range cs J e hsub
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (face_stable_iff e h he t).mp (Finset.mem_filter.mp hs).2⟩, rfl⟩
  · intro t ht
    rw [count_face e h hb he t (Finset.mem_filter.mp ht).2, image_face, pow_add, mul_assoc]

end Langlands.Endoscopy.CoTempered.ComponentEuler.FixedWeyl
