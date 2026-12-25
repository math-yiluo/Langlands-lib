import Langlands.Stabilization.Local.StableSupport
import Langlands.Stabilization.Local.CompactWeightedProof

/-! # Proof of MW VIII.2.5: compact support of the stable compact weighted integrals -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.StableSystem
open Endoscopy.SimultaneousTransfer CompactSystem

universe u v w r k m s z

variable {ι : Type w} {A B : ι → Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W]
    (S : StableSystem.{u,v,w,r,k} A B W)

/-- One unfolding of the well-founded recursion defining `subtract`. -/
theorem subtract_eq {V : Type*} [AddCommGroup V] [Module ℂ V] (base : Row A V) (G : ι) :
    S.subtract base G = base G - ∑ s : S.Proper G, S.coeff G s •
      (S.subtract base (S.child G s)).comp ((S.lift (S.child G s)).comp (S.transfer G s)) := by
  unfold subtract
  rw [WellFounded.fix_eq]
  rfl

/-- MW VIII.2.5: the compactness property VIII.1.9(2) of the rows `cI γ` passes to the
stable compact weighted integrals `S.stableIntegral (cI γ)` and to their values
`S.stable (cI γ)` on stable classes. -/
theorem stableSupport : StableSupportStatement.{u,v,w,r,k,m,s,z} := by
  intro ι A B W _ _ S M X _ _ _ Γ supp cI hcI
  have key : ∀ n, ∀ G, S.dim G = n → SupportedOnCompact M supp
      (fun γ (x : (A G).Q) => S.stableIntegral (cI γ) G x) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro G hG x
      obtain ⟨Ω₀, hΩ₀, h₀⟩ := hcI G x
      have hs : ∀ p : S.Proper G, ∃ Ω : Set X, IsCompact Ω ∧ ∀ γ,
          Disjoint (supp γ) (saturation M Ω) →
          S.stableIntegral (cI γ) (S.child G p)
            (S.lift (S.child G p) (S.transfer G p x)) = 0 := by
        intro p
        exact ih _ (hG ▸ S.smaller G p) _ rfl _
      choose Ω hΩ hvan using hs
      refine ⟨Ω₀ ∪ ⋃ p, Ω p, hΩ₀.union (isCompact_iUnion hΩ), ?_⟩
      intro γ hγ
      show S.subtract (cI γ) G x = 0
      rw [subtract_eq]
      have h0 : cI γ G x = 0 := h₀ γ (hγ.mono_right (saturation_mono M Set.subset_union_left))
      simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.comp_apply]
      rw [h0, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [show S.subtract (cI γ) (S.child G p) (S.lift (S.child G p) (S.transfer G p x)) = 0
        from hvan p γ (hγ.mono_right (saturation_mono M
          (Set.subset_union_of_subset_right (Set.subset_iUnion Ω p) _))), smul_zero]
  intro G
  refine ⟨key _ G rfl, fun y => ?_⟩
  obtain ⟨Ω, hΩ, h⟩ := key _ G rfl (S.lift G y)
  exact ⟨Ω, hΩ, fun γ hγ => h γ hγ⟩

end Langlands.Stabilization.Local.StableSystem
