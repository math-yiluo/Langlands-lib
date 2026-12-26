import Langlands.Endoscopy.CoTempered.MixedNormalized

/-! # The induction side from a single twisted operator -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Filter _root_.Topology Langlands.Endoscopy.LocalFactor

universe g₀ u₀ v₀ w₀

namespace MixedOperators.Normalized

variable {G : Type g₀} [Group G] {U : Type u₀} [AddCommGroup U] [Module ℂ U]
  {V : Type v₀} [AddCommGroup V] [Module ℂ V] {W : Type w₀} [AddCommGroup W] [Module ℂ W]
  {δ : Representation ℂ G U} {I : Representation ℂ G V} {π : Representation ℂ G W}

/-- The induction side from one operator `M` on the middle term that is twisted by `θ`,
induces `A` on the quotient and acts on the submodule as `c • S`, for a nonzero scalar `c`
that is the value at `0` of the holomorphic extension of `b / a`, where `a` does not vanish
near `0`. The middle family is constant and the diagonal family is `S` rescaled by the
holomorphic extension of `a * c / b`. -/
def ofLift {E : MixedTransition.Extension δ I π} {θ : G ≃* G} {a b : ℂ → ℂ}
    {S : U ≃ₗ[ℂ] U} {A : W ≃ₗ[ℂ] W} (M : Module.End ℂ V) (c : ℂ) (hc : c ≠ 0)
    (twisted : ∀ g x, M (I g x) = I (θ g) (M x))
    (onQuot : ∀ x, E.q (M x) = A (E.q x))
    (onSub : ∀ x, M (E.j x) = c • E.j (S x))
    (ha : ∀ᶠ z in 𝓝[≠] (0 : ℂ), a z ≠ 0)
    (lim : ExtendsAtZero (fun z => b z / a z) c) :
    Normalized E θ a b S A :=
  ofScaled (fun _ => M) (fun _ => S.toLinearMap)
    (fun z => if z = 0 then 1 else a z * c / b z)
    (fun _ _ => analyticAt_const) (fun _ _ => analyticAt_const)
    (by
      obtain ⟨g, hg, hg0, hfg⟩ := lim
      have hga : AnalyticAt ℂ (fun z => c / g z) 0 :=
        analyticAt_const.div hg (by rw [hg0]; exact hc)
      refine hga.congr ?_
      have h := eventually_nhdsWithin_iff.mp (hfg.and ha)
      filter_upwards [h] with z hz
      by_cases hz0 : z = 0
      · subst hz0
        simp [hg0, hc]
      · obtain ⟨hz1, hz2⟩ := hz hz0
        simp only [hz0, ite_false]
        have hb : b z = g z * a z := by
          rw [← hz1]
          field_simp
        rw [hb, mul_comm (g z) (a z), mul_div_mul_left _ _ hz2])
    (by simp)
    twisted onQuot rfl
    (by
      obtain ⟨g, hg, hg0, hfg⟩ := lim
      have hgne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z ≠ 0 :=
        nhdsWithin_le_nhds (hg.continuousAt.eventually_ne (by rw [hg0]; exact hc))
      intro x
      filter_upwards [hfg, ha, hgne, self_mem_nhdsWithin] with z hz1 hz2 hz3 hz4
      have hb : b z = g z * a z := by
        rw [← hz1]
        field_simp
      have hb0 : b z ≠ 0 := by rw [hb]; exact mul_ne_zero hz3 hz2
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz4
      simp only [hz4, ite_false, LinearEquiv.coe_coe]
      rw [onSub, smul_smul, mul_div_cancel₀ _ hb0])

/-- The value at `0` of the middle family acts on the submodule as `c • S`, where `c` is
the value at `0` of the holomorphic extension of `b / a` and `a` does not vanish near `0`. -/
theorem middle_zero_apply_j {E : MixedTransition.Extension δ I π} {θ : G ≃* G} {a b : ℂ → ℂ}
    {S : U ≃ₗ[ℂ] U} {A : W ≃ₗ[ℂ] W} (n : Normalized E θ a b S A) {c : ℂ}
    (ha : ∀ᶠ z in 𝓝[≠] (0 : ℂ), a z ≠ 0)
    (lim : ExtendsAtZero (fun z => b z / a z) c) (x : U) :
    n.middle 0 (E.j x) = c • E.j (S x) := by
  obtain ⟨g, hg, hg0, hfg⟩ := lim
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun ℓ => ?_
  rw [map_sub, sub_eq_zero]
  have h₁ : AnalyticAt ℂ (fun z => ℓ (n.middle z (E.j x))) 0 := n.reg (E.j x) ℓ
  have h₂ : AnalyticAt ℂ (fun z => g z * (ℓ.comp E.j.toLinearMap) (n.diagonal z x)) 0 :=
    hg.mul (n.regSub x (ℓ.comp E.j.toLinearMap))
  have heq : (fun z => ℓ (n.middle z (E.j x))) =ᶠ[𝓝[≠] (0 : ℂ)]
      fun z => g z * (ℓ.comp E.j.toLinearMap) (n.diagonal z x) := by
    filter_upwards [n.natural x, hfg, ha] with z hz hz1 hz2
    have hb : b z = g z * a z := by
      rw [← hz1]
      field_simp
    have h := congrArg ℓ hz
    rw [map_smul, map_smul, hb, smul_eq_mul, smul_eq_mul, mul_comm (g z) (a z), mul_assoc]
      at h
    simpa using mul_left_cancel₀ hz2 h
  have hlim := tendsto_nhds_unique
    (h₁.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((h₂.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm)
  rw [hlim]
  simp [n.onDiag, hg0]

end MixedOperators.Normalized

end Langlands.Endoscopy.CoTempered
