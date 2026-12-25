import Langlands.Stabilization.Local.WeightedCharacters.Unramified
import Langlands.Stabilization.Local.WeightedCharacters.DescentFibreProof

/-! # Descent for the endoscopic unramified weighted character -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Langlands.Stabilization.Local.Weighted Filter
open Classical

universe u v w x

namespace UnramifiedSystem

variable {Z : Type} [CommGroup Z] {T : Subgroup Z}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Λ : Type v} (S : UnramifiedSystem T E Λ)

theorem transfer_stableStep (hS : S.Compatible) (f g : S.StableValues) :
    S.transfer (S.stableStep f g) = S.ordinaryStep (S.transfer f) (S.transfer g) := by
  funext l
  unfold transfer sumTranslates stableStep ordinaryStep
  conv_lhs => simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro b _
  obtain ⟨hcomp, hsup, hfin, hocc⟩ := hS.2 l b
  let i := b.val.1
  let j := b.val.2
  obtain ⟨U, hU, -, hD⟩ := (descentFibre.{u} T (S.A l) (S.A i) (S.A j) hsup
    (S.projects l b) hfin).2.2.2 (S.support i) (S.support j)
  change ∀ t, t ∈ U ↔ S.occurs l b t at hU
  have hsub : U ⊆ S.support l := fun t ht => (hocc t ((hU t).mp ht)).1
  have heq := (hD (S.D l) (S.D i) (S.D j)
    (fun t ht => (hS.1 i t ht).1) (fun t ht => (hS.1 j t ht).1)
    (fun t ht => ⟨(hS.1 l t (hsub ht)).1, (hocc t ((hU t).mp ht)).2,
      (hS.1 l t (hsub ht)).2⟩)).2 (S.a l) S.aM (S.a i) (S.a j) hcomp (f i) (g j)
  refine Eq.trans ?_ heq
  refine Eq.trans (Finset.sum_subset hsub ?_).symm ?_
  · intro t _ ht
    rw [ite_eq_right (mt (hU t).mpr ht), mul_zero]
  · refine Finset.sum_congr rfl ?_
    intro t ht
    rw [ite_eq_left ((hU t).mp ht)]
    rfl

end UnramifiedSystem

theorem unramifiedDescent : UnramifiedDescentStatement.{u,v,w,x} := by
  intro Z _ T E _ _ _ Λ _ S hS
  refine ⟨S.transfer_stableStep hS, ?_⟩
  intro I Ω F r s hsingle
  have htree (a : WeightTree I) :
      (fun z => S.ordinary (r z) a) =ᶠ[F] (fun z => S.endoscopic (s z) a) := by
    induction a with
    | single i =>
      filter_upwards [eventually_all.mpr (hsingle i)] with z hz
      exact funext hz
    | join a b ha hb =>
      filter_upwards [ha, hb] with z h₁ h₂
      change S.ordinary (r z) a = S.transfer (S.stable (s z) a) at h₁
      change S.ordinary (r z) b = S.transfer (S.stable (s z) b) at h₂
      simp only [UnramifiedSystem.ordinary, UnramifiedSystem.endoscopic,
        UnramifiedSystem.stable, S.transfer_stableStep hS, h₁, h₂]
  refine ⟨htree, fun a b => ⟨?_, ?_⟩⟩
  · exact fun h => (htree a).symm.trans (h.trans (htree b))
  · exact fun h => (htree a).trans (h.trans (htree b).symm)

end Langlands.Stabilization.Local.WeightedCharacters
