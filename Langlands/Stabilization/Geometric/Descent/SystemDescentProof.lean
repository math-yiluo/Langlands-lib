import Langlands.Stabilization.Geometric.Descent.SystemDescent
import Langlands.Stabilization.Geometric.Descent.InvariantDescentProof

/-! # Invariant descent for a simultaneous solution and uniqueness of the inner terms -/

open Langlands.Global Langlands.GroupScheme Filter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

/-- Two finitely supported weighted sums with the same total determine the same
value at a nonzero weight if all other coordinates agree. -/
private theorem eq_at_of_weighted_sums_eq {I : Type*} (w a b : I → ℂ) (c : ℂ)
    (ha : (Function.support fun i => w i * a i).Finite ∧ c = ∑ᶠ i, w i * a i)
    (hb : (Function.support fun i => w i * b i).Finite ∧ c = ∑ᶠ i, w i * b i)
    (i : I) (hi : w i ≠ 0) (hoff : ∀ j, j ≠ i → a j = b j) : a i = b i := by
  have h : ∑ᶠ j, (w j * a j - w j * b j) = 0 := by
    rw [finsum_sub_distrib ha.1 hb.1, ← ha.2, ← hb.2, sub_self]
  rw [finsum_eq_single _ i] at h
  · exact mul_left_cancel₀ hi (sub_eq_zero.mp h)
  · intro j hj
    rw [hoff j hj, sub_self]

set_option maxHeartbeats 800000 in
/-- For a simultaneous coefficient system, the measured slices determine unique
zero-extended inner scalars and give (1.4) for every set of representatives. -/
theorem systemDescent : SystemDescentStatement.{u,v,w,r} := by
  intro hc hb hclass ho hR hu hcl F _ _ G Q q
  filter_upwards [RationalFibre.eventually_boundedRep q hclass hc] with S hrep
  intro hS K hK hint χ hζ T A C P X _ e he hadm f hproj hslices c wt terms
  have descent (a) (ha : terms a)
      (b : ∀ d : RationalFibre q c, (Q.component d.val.1).points)
      (hb' : ∀ d, ConjClasses.mk (b d) = d.val.2.val) :
      (Function.support fun d => fibreWeight q c (q.imageLevels K) b d * a d).Finite ∧
        C.aEll e = rationalDescentSum q c (q.imageLevels K) b a := by
    choose R W hW using fun d => (ha d).2
    let Z := SystemSlice.sum hint R W
    have rows : Z.CompleteRows f := SystemSlice.completeRows hint R W f hc hb ho hR hζ hu hcl hK
      (fun d h => (hW d h).1)
    obtain ⟨hfin, hsum⟩ := rows.descent hc hK invariantDescent hproj hS he hadm
    have hinner : Z.inner = a := by
      funext d
      by_cases h : Z.weight d ≠ 0
      · exact (Z.inner_eq d h).trans (hW d h).2.symm
      · exact (dite_eq_right h).trans ((ha d).1 (not_ne_iff.mp h)).symm
    have hw : (fun d => Z.weight d * Z.inner d) =
        fun d => fibreWeight q c (q.imageLevels K) b d * a d := by
      rw [hinner]
      exact funext fun d => congrArg (· * a d) (Z.weight_eq_image b hb' d)
    exact ⟨hw ▸ hfin, hsum.trans (congrArg finsum hw)⟩
  refine ⟨?_, descent⟩
  let R := fun d h => Classical.choice (hrep hS K hK hint χ c d h)
  choose W M using fun d h => hslices d (R d h)
  let Z := SystemSlice.sum hint R W
  have hz : terms Z.inner := by
    intro d
    refine ⟨fun h => dite_eq_right (not_ne_iff.mpr h), fun h => ?_⟩
    exact ⟨R d h, W d h, M d h, Z.inner_eq d h⟩
  refine ⟨Z.inner, hz, ?_⟩
  intro a ha
  funext d
  by_cases h : wt d = 0
  · exact ((ha d).1 h).trans ((hz d).1 h).symm
  let g := Function.update Z.inner d (a d)
  have hg : terms g := by
    intro j
    by_cases hj : j = d
    · subst j
      simpa only [g, Function.update_self] using ha d
    · simpa only [g, Function.update_of_ne hj] using hz j
  have canonical (b) (hb : terms b) :=
    descent b hb (fun i => i.val.2.rep) (fun i => i.val.2.mk_rep)
  have hd := eq_at_of_weighted_sums_eq wt g Z.inner (C.aEll e) (canonical g hg)
    (canonical Z.inner hz) d h (fun _ hj => Function.update_of_ne hj _ _)
  simpa only [g, Function.update_self] using hd

end Langlands.Stabilization.Geometric.Descent
