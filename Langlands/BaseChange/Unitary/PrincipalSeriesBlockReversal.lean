import Langlands.BaseChange.Unitary.SimilitudeLevelLevi
import Langlands.BaseChange.Unitary.PrincipalSeriesMirrorPermutations

/-! # Reversing the blocks of a standard Levi -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

namespace StandardLeviShape

variable {n : ℕ} {D : UnramifiedUnitaryDatum n} (P : Option (StandardLeviShape D)) (w : D.W)

private def Endpoints (i a b : Fin n) : Prop :=
  blockLabel P w a = blockLabel P w i ∧ blockLabel P w b = blockLabel P w i ∧
  ∀ j, blockLabel P w j = blockLabel P w i → a ≤ j ∧ j ≤ b

private theorem exists_endpoints (i : Fin n) : ∃ a b, Endpoints P w i a b := by
  let s := Finset.univ.filter fun j => blockLabel P w j = blockLabel P w i
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  refine ⟨s.min' hs, s.max' hs, (Finset.mem_filter.mp (s.min'_mem hs)).2,
    (Finset.mem_filter.mp (s.max'_mem hs)).2, fun j hj => ?_⟩
  have hj' : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
  exact ⟨s.min'_le j hj', s.le_max' j hj'⟩

private theorem exists_reflected (i : Fin n) :
    ∃ j, blockLabel P w j = blockLabel P w i ∧
      ∀ a b, Endpoints P w i a b → j.val + i.val = a.val + b.val := by
  obtain ⟨a,b,ha,hb,h⟩ := exists_endpoints P w i
  obtain ⟨hai,hib⟩ := h i rfl
  let j : Fin n := ⟨a.val + b.val - i.val, by omega⟩
  have haj : a ≤ j := by simp only [Fin.le_def,j]; omega
  have hjb : j ≤ b := by simp only [Fin.le_def,j]; omega
  refine ⟨j, le_antisymm ((blockLabel_mono P w hjb).trans_eq hb)
    (ha.ge.trans (blockLabel_mono P w haj)), ?_⟩
  rintro c d ⟨hc,hd,h'⟩
  have := h c hc
  have := h d hd
  have := h' a ha
  have := h' b hb
  simp only [j]
  omega

private def reflected (i : Fin n) : Fin n := (exists_reflected P w i).choose

private theorem reflected_involutive : Function.Involutive (reflected P w) := by
  intro i
  obtain ⟨a,b,hab⟩ := exists_endpoints P w i
  have hi : blockLabel P w (reflected P w i) = blockLabel P w i :=
    (exists_reflected P w i).choose_spec.1
  have hab' : Endpoints P w (reflected P w i) a b := by
    unfold Endpoints
    rw [hi]
    exact hab
  have h1 := (exists_reflected P w i).choose_spec.2 a b hab
  have h2 := (exists_reflected P w (reflected P w i)).choose_spec.2 a b hab'
  unfold reflected at *
  omega

/-- The order reversing permutation on each coordinate block, including the single
block of the full group when the shape is absent. -/
def blockReversal : Equiv.Perm (Fin n) :=
  ⟨reflected P w, reflected P w, reflected_involutive P w, reflected_involutive P w⟩

theorem blockLabel_reversal (i : Fin n) :
    blockLabel P w (blockReversal P w i) = blockLabel P w i :=
  (exists_reflected P w i).choose_spec.1

theorem blockReversal_apply_apply (i : Fin n) :
    blockReversal P w (blockReversal P w i) = i := reflected_involutive P w i

private theorem reversal_sum (i a b : Fin n) (h : Endpoints P w i a b) :
    (blockReversal P w i).val + i.val = a.val + b.val :=
  (exists_reflected P w i).choose_spec.2 a b h

theorem blockReversal_lt {i j : Fin n} (h : i < j)
    (he : blockLabel P w i = blockLabel P w j) :
    blockReversal P w j < blockReversal P w i := by
  obtain ⟨a,b,hab⟩ := exists_endpoints P w i
  have hab' : Endpoints P w j a b := by
    unfold Endpoints
    rw [← he]
    exact hab
  have := reversal_sum P w i a b hab
  have := reversal_sum P w j a b hab'
  omega

theorem blockReversal_bar (i : Fin n) :
    blockReversal P (D.bar w) i = (blockReversal P w i.rev).rev := by
  obtain ⟨a,b,ha,hb,h⟩ := exists_endpoints P w i.rev
  have hab : Endpoints P (D.bar w) i b.rev a.rev := by
    refine ⟨(blockLabel_bar_eq_iff P w _ _).mpr ?_, (blockLabel_bar_eq_iff P w _ _).mpr ?_,
      fun j hj => ?_⟩
    · rwa [Fin.rev_rev]
    · rwa [Fin.rev_rev]
    · obtain ⟨ha',hb'⟩ := h j.rev ((blockLabel_bar_eq_iff P w _ _).mp hj)
      simp only [Fin.le_def, Fin.val_rev] at ha' hb' ⊢
      omega
  have h1 := reversal_sum P w i.rev a b ⟨ha,hb,h⟩
  have h2 := reversal_sum P (D.bar w) i b.rev a.rev hab
  rw [Fin.ext_iff, Fin.val_rev]
  rw [Fin.val_rev] at h1
  rw [Fin.val_rev, Fin.val_rev] at h2
  omega

end StandardLeviShape

namespace SimilitudeModel

open StandardLeviShape

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)
  (P : Option (StandardLeviShape C.unitary))

theorem isMirrorFamily_blockReversal : C.IsMirrorFamily (blockReversal P) :=
  blockReversal_bar P

theorem blockReversal_positiveEntry (e : C.unitary.W × Fin n × Fin n)
    (he : C.IsPositiveEntry P e) : blockReversal P e.1 e.2.2 < blockReversal P e.1 e.2.1 := by
  rw [C.isPositiveEntry_iff_blockLabel] at he
  exact blockReversal_lt P _ he.1 he.2

end SimilitudeModel

end Langlands.BaseChange.Unitary
