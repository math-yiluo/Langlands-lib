import Langlands.Stabilization.Local.WeightedCharacters.GeometricStabilization
import Langlands.Stabilization.Local.WeightedCharacters.TraceTransferProof
import Langlands.Stabilization.Local.WeightedCharacters.EndoscopicComparisonProof

/-! # Levi induction for invariant spectral stabilization -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open MeasureTheory Classical Finset Filter

universe u v w k r i a b c d

variable {W : Type k} [Group W] [TopologicalSpace W]
    (S : SpectralComparison.{u,v,w,k,r,i} W)

namespace SpectralComparison

lemma endoscopic_sum (hs : S.G.Stabilized) : S.H.C.compactE S.H.f = ∑ l, S.endoscopic l := by
  have hm := ((traceTransfer.{u,v,w,k,r,i,0} (W := W)).1 S.H S.G S.comparison hs).1
  have he := ((endoscopicComparison S.H.P S.H.R S.H.D S.H.C S.H.θ S.H.f).2.2 S.expands).1
  refine he.trans (sum_congr rfl fun l _ => sum_congr rfl fun t _ => ?_)
  rw [S.H.C.compatible_apply S.H.f S.H.x l t ⟨S.stable l t, hm l t⟩]

lemma compact_sum : S.compact = ∑ l, S.ordinary l :=
  ordinary_sum S.H.D S.H.θ S.H.recθ S.J S.recursion S.H.f

lemma compact_iff (hs : S.G.Stabilized) (ih : ∀ l, l ≠ ⊤ → S.endoscopic l = S.ordinary l) :
    S.H.C.compactE S.H.f = S.compact ↔ S.endoscopic ⊤ = S.ordinary ⊤ := by
  rw [S.endoscopic_sum hs, S.compact_sum, ← sub_eq_zero, ← sum_sub_distrib,
    sum_eq_single_of_mem ⊤ (mem_univ _), sub_eq_zero]
  exact fun l _ hl => sub_eq_zero.mpr (ih l hl)

variable {S}

lemma Reduction.compact_eq (R : SpectralComparison.Reduction.{u,v,w,k,r,i,a,b,c} S)
    (hs : R.Stabilized) : S.H.C.compactE S.H.f = S.compact := by
  rw [R.transferred, R.original]
  refine sum_congr rfl fun l _ => congrArg (R.weight l * ·) ?_
  exact integral_congr_ae (Eventually.of_forall fun y =>
    (traceTransfer (W := W)).2 (R.Q l y) (hs l y))

end SpectralComparison

lemma LeviComparisons.invariant_eq (F : LeviComparisons.{u,v,w,k,r,i,a,b,c,d} W)
    (hs : F.Stabilized) (j : F.I) : (F.term j).endoscopic ⊤ = (F.term j).ordinary ⊤ := by
  induction j using (measure F.rank).wf.induction with
  | h j ih =>
    have hl : ∀ l, l ≠ ⊤ → (F.term j).endoscopic l = (F.term j).ordinary l := by
      intro l hne
      obtain ⟨n, hn, he, ho⟩ := F.lower j l hne
      exact he.trans ((ih n hn).trans ho.symm)
    exact ((F.term j).compact_iff (hs j).1 hl).mp ((F.reduction j).compact_eq (hs j).2)

theorem geometricStabilization : GeometricStabilizationStatement.{u,v,w,k,r,i,a,b,c,d} := by
  intro W _ _
  refine ⟨fun S hs => ⟨S.endoscopic_sum hs, S.compact_sum, S.compact_iff hs,
    fun R => R.compact_eq⟩, ?_⟩
  intro F hs j
  let S := F.term j
  have he := F.invariant_eq hs j
  refine ⟨he, fun f hf => ?_⟩
  have hx : S.H.x ⊤ = (S.H.B ⊤).classOf (S.H.D.incl ⊤ f) := by
    unfold LocalComparison.x
    rw [← hf]
    exact (compactComparison S.H.D S.H.θ S.H.recθ).2.2.1 ⊤ f
  rw [← hx]
  exact he

end Langlands.Stabilization.Local.WeightedCharacters
