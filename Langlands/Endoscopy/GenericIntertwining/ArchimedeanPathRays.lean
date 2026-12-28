import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEpsilonReturn
import Langlands.Endoscopy.GenericIntertwining.LiftScalar

/-! # Grouping the factors of a signed path by wall directions -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive
open scoped Pointwise Classical

namespace Langlands.Endoscopy.GenericIntertwining.LiftScalar.Path

variable {V W ι : Type*} [AddCommGroup V] [DecidableEq V]
  [AddCommGroup W] [Module ℝ W] {Φ : RootArrangement W}
  (P : Path V) (C : Φ.Labeling ι) (i j k : ι)

def support : Finset V := P.P₁ ∪ -P.P₁

theorem neg_support {β : V} (h : β ∈ P.support) : -β ∈ P.support := by
  rcases Finset.mem_union.mp h with h | h
  · exact Finset.mem_union.mpr (.inr (Finset.mem_neg'.mpr (by simpa using h)))
  · exact Finset.mem_union.mpr (.inl (Finset.mem_neg'.mp h))

/-- Directions in the initial chamber, with the signs of the transported labels. -/
structure Rays where
  dir : V → W
  neg : ∀ β ∈ P.support, dir (-β) = -dir β
  start : ∀ β ∈ P.support, β ∈ P.P₁ ↔ dir β ∈ C.pos i
  middle : ∀ β ∈ P.support, P.w₁ β ∈ P.P₂ ↔ dir β ∈ C.pos j
  finish : ∀ β ∈ P.support, P.w₂ (P.w₁ β) ∈ P.P₃ ↔ dir β ∈ C.pos k

namespace Rays

variable {P C i j k} (d : P.Rays C i j k) {M : Type*} [CommMonoid M]

def fibre (α : W) : Finset V := P.support.filter fun β => d.dir β = α

def group (f : V → M) (α : W) : M := ∏ β ∈ d.fibre α, f β

theorem group_neg (f : V → M) (α : W) :
    d.group f (-α) = d.group (fun β => f (-β)) α := by
  have neg_mem {β : V} {γ : W} (h : β ∈ d.fibre γ) : -β ∈ d.fibre (-γ) := by
    obtain ⟨hβ, he⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨P.neg_support hβ, (d.neg β hβ).trans (congrArg Neg.neg he)⟩
  unfold group
  refine Finset.prod_bij' (fun β _ => -β) (fun β _ => -β) ?_ (fun _ h => neg_mem h)
    (fun β _ => neg_neg β) (fun β _ => neg_neg β) ?_
  · exact fun _ h => by simpa using neg_mem h
  · exact fun β _ => congrArg f (neg_neg β).symm

private theorem prod_of_mem (A : Finset V) (B : Finset W) (f : V → M)
    (h : ∀ β, β ∈ A ↔ β ∈ P.support ∧ d.dir β ∈ B) :
    (∏ α ∈ B, d.group f α) = ∏ β ∈ A, f β := by
  have maps : ∀ β ∈ A, d.dir β ∈ B := fun β hβ => ((h β).mp hβ).2
  refine Eq.trans ?_ (Finset.prod_fiberwise_of_maps_to maps f)
  refine Finset.prod_congr rfl fun α hα => ?_
  unfold group fibre
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext β
  simp only [Finset.mem_filter, h]
  by_cases he : d.dir β = α <;> simp [he, hα]

private theorem minus_mem {s : Finset V} (hs : Disjoint s (-s)) {v : V}
    (hv : v ∈ s ∪ -s) : -v ∈ s ↔ v ∉ s := by
  constructor
  · exact fun ht hm => Finset.disjoint_left.mp hs hm (Finset.mem_neg'.mpr ht)
  · exact fun hn => Finset.mem_neg'.mp ((Finset.mem_union.mp hv).resolve_left hn)

private theorem middle_neg (β : V) (h : β ∈ P.support) :
    -P.w₁ β ∈ P.P₂ ↔ d.dir β ∉ C.pos j :=
  (minus_mem P.disj₂ (P.maps₁ β h)).trans (not_congr (d.middle β h))

private theorem finish_neg (β : V) (h : β ∈ P.support) :
    -P.w₂ (P.w₁ β) ∈ P.P₃ ↔ d.dir β ∉ C.pos k :=
  (minus_mem P.disj₃ (P.maps₂ _ (P.maps₁ β h))).trans (not_congr (d.finish β h))

theorem prod_first (f : V → M) :
    (∏ α ∈ C.crossings i j, d.group f α) = ∏ β ∈ P.first, f β := by
  refine d.prod_of_mem _ _ f fun β => ?_
  rw [first, Finset.mem_filter, C.mem_crossings]
  exact and_congr_right fun h => and_congr (d.start β h) (d.middle_neg β h)

theorem prod_second (f : V → M) :
    (∏ α ∈ C.crossings j k, d.group f α) = ∏ β ∈ P.second, f β := by
  refine d.prod_of_mem _ _ f fun β => ?_
  rw [second, Finset.mem_filter, C.mem_crossings]
  exact and_congr_right fun h => and_congr (d.middle β h) (d.finish_neg β h)

theorem prod_direct (f : V → M) :
    (∏ α ∈ C.crossings i k, d.group f α) = ∏ β ∈ P.direct, f β := by
  refine d.prod_of_mem _ _ f fun β => ?_
  rw [direct, Finset.mem_filter, C.mem_crossings]
  exact and_congr_right fun h => and_congr (d.start β h) (d.finish_neg β h)

theorem prod_returning (f : V → M) :
    (∏ α ∈ C.returns i j k, d.group f α) = ∏ β ∈ P.returning, f β := by
  refine d.prod_of_mem _ _ f fun β => ?_
  rw [returning, Finset.mem_filter, C.mem_returns, and_assoc]
  exact and_congr_right fun h => and_congr (d.start β h)
    (and_congr (d.middle_neg β h) (d.finish β h))

theorem prod_pairs (f : V → M) :
    (∏ α ∈ C.returns i j k, d.group f α * d.group f (-α)) =
      ∏ β ∈ P.returning, f β * f (-β) := by
  rw [← d.prod_returning]
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [group_neg, group, group, group, Finset.prod_mul_distrib]

end Rays
end Langlands.Endoscopy.GenericIntertwining.LiftScalar.Path
