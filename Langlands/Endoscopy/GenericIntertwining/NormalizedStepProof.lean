import Langlands.Endoscopy.GenericIntertwining.NormalizedStep
import Mathlib.Analysis.Meromorphic.Order

/-! # Proof of the normalized step in a common outer Levi -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Filter
open scoped _root_.Topology

universe u v

/-- Two functions meromorphic on a preconnected set that agree on a punctured
neighbourhood of one of its points, and are continuous at a second point of it,
agree at the second point. -/
theorem eq_at_of_meromorphicOn_of_eventuallyEq {a b : ℂ → ℂ} {Ω : Set ℂ} {s z : ℂ}
    (ha : MeromorphicOn a Ω) (hb : MeromorphicOn b Ω) (hΩ : IsPreconnected Ω)
    (hs : s ∈ Ω) (hz : z ∈ Ω) (h : a =ᶠ[𝓝[≠] s] b)
    (hca : ContinuousAt a z) (hcb : ContinuousAt b z) : a z = b z := by
  have hm : MeromorphicOn (a - b) Ω := ha.sub hb
  have hs' : meromorphicOrderAt (a - b) s = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [h] with y hy
    simp [hy]
  have hz' := hm.meromorphicOrderAt_eq_top_of_isPreconnected hΩ hs hz hs'
  exact sub_eq_zero.mp (tendsto_nhds_unique_of_eventuallyEq (hca.sub hcb).continuousWithinAt
    tendsto_const_nhds (meromorphicOrderAt_eq_top_iff.mp hz'))

/-- Linear functionals separate the points of a complex vector space. -/
theorem eq_of_forall_dual_eq {V : Type*} [AddCommGroup V] [Module ℂ V] {a b : V}
    (h : ∀ ℓ : Module.Dual ℂ V, ℓ a = ℓ b) : a = b :=
  sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℂ (a - b)).mp
    (fun ℓ => by rw [map_sub, h, sub_self]))

open Refinement

/-- Descent of the normalized operator at zero for a representative in the
common outer Levi, as used in KMSW Lemma 2.7.2. -/
theorem normalizedStep : NormalizedStepStatement.{u,v} := by
  intro G _ _ _ _ _ Q L U D S T w K _ hwK hM hT e _ _ _ _ μ ν hμν V _ _ π hπ R J r s Ω
    hΩ hs h0 hr hL
  -- Near `s`, away from `s`, the ambient operator is induced from the inner one.
  have hnear : ∀ᶠ z in 𝓝[≠] s, ∀ (f : S.direct (family S π hπ z)) (x : G),
      (R z f).1.1 x = (J z (S.slice (family S π hπ z) x f)).1.1 1 := by
    filter_upwards [hL.ambient, hL.inner, hr] with z ha hi hrz
    have key := Refinement.eq_induce_of_hasWeylIntegral S T w hT (family S π hπ z) μ e
      K hwK hM (r z • J z) (r z • R z) (by intro φ; rw [hμν]; exact hi φ)
      (fun f x => ha f x)
    rw [induce_smul] at key
    intro f x
    have hx : r z • (R z f).1.1 x = r z • (induce (J z) f).1.1 x :=
      congrArg (fun X : (S.direct (family S π hπ z)).representation.IntertwiningMap
        (T.direct (SmoothRep.pullback e (family S π hπ z))).representation =>
          (X f).1.1 x) key
    rw [← induce_eval]
    exact smul_right_injective V hrz hx
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f₀
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change (R 0 f₀).1.1 x = (induce (J 0) f₀).1.1 x
  rw [induce_eval]
  obtain ⟨f, hf0, hreg⟩ := hL.regular f₀
  apply eq_of_forall_dual_eq (V := V)
  intro ℓ
  obtain ⟨ha, hb, hca, hcb⟩ := hreg x ℓ
  have hab := eq_at_of_meromorphicOn_of_eventuallyEq ha hb hΩ hs h0
    (by
      filter_upwards [hnear] with z hz
      rw [hz])
    hca hcb
  simpa only [hf0] using hab

end Langlands.Endoscopy.GenericIntertwining
