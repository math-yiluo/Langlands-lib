import Langlands.Endoscopy.CoTempered.RawContinuation
import Langlands.Endoscopy.CoTempered.RadicalComparisonProof
import Langlands.Endoscopy.CoTempered.RawIntegralProof
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Continuing the raw comparison in the section charts -/

namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Filter _root_.Topology

universe g r v v₀

/-- Equality of a pair of meromorphic coefficients at any common point of continuity. -/
private theorem coefficient_eq {A B : ℂ → ℂ} {z s : ℂ}
    (hA : MeromorphicOn A Set.univ) (hB : MeromorphicOn B Set.univ)
    (hz : A =ᶠ[𝓝[≠] z] B) (ha : ContinuousAt A s) (hb : ContinuousAt B s) : A s = B s := by
  have hzero : meromorphicOrderAt (A - B) z = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr (hz.mono fun _ h => sub_eq_zero.mpr h)
  have hs := (hA.sub hB).meromorphicOrderAt_eq_top_of_isPreconnected
    isPreconnected_univ (Set.mem_univ z) (Set.mem_univ s) hzero
  exact sub_eq_zero.mp (tendsto_nhds_unique_of_eventuallyEq (ha.sub hb).continuousWithinAt
    tendsto_const_nhds (meromorphicOrderAt_eq_top_iff.mp hs))

/-- Transport the comparison from the convergent integrals, continue in the charts,
and use the prescribed multipliers on the punctured neighborhood of zero. -/
theorem rawContinuation : RawContinuationStatement.{g,r,v,v₀} := by
  intro G _ _ _ _ _ _ P M N D R hclosed _ _ _ _ _ _ μ _ ν ν₀ u₀ hsame hν hν₀
    F H K B a b hconv hreg hmul
  obtain ⟨e, he, hmeasure⟩ := radicalComparison.{g,g} R
  have heν := hmeasure μ ν ν₀ id u₀ hsame hν hν₀
  obtain ⟨z, hz⟩ := hconv
  have hraw : ∀ᶠ t in 𝓝[≠] z, ∀ f,
      (K t).J₀ ((F t).left.includeImage f) = (F t).right.includeImage ((K t).J f) := by
    filter_upwards [hz] with t ht
    obtain ⟨C⟩ := ht
    intro f
    have h := rawIntegral R hclosed μ ν ν₀ e hν he heν C.π C.σ C.i _ _
      C.maximal C.refined (C.source f)
    apply EquivLike.injective C.target₀
    simpa only [Representation.IntertwiningMap.comp_apply, Representation.Equiv.coe_toIntertwiningMap,
      ← C.include_left, Representation.Equiv.symm_apply_apply, C.include_right] using h
  filter_upwards [hreg.2, hmul] with s hs hm
  refine ⟨(K s).J, (K s).J₀, hm.1, hm.2, ?_⟩
  intro f
  obtain ⟨x, rfl⟩ := (H.source s).surjective f
  apply (H.bottom s).injective
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  rw [map_sub, sub_eq_zero]
  apply coefficient_eq (z := z) (hreg.1 x l).1 (hreg.1 x l).2 _ (hs x l).1 (hs x l).2
  filter_upwards [hraw] with t ht
  exact congrArg (fun y => l (H.bottom t y)) (ht (H.source t x))

end Langlands.Endoscopy.CoTempered.MainDiagram
