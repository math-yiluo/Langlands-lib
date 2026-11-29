import Langlands.GroupTheory.ProPDiscreteImage
import Mathlib.Algebra.CharP.Lemmas

/-! # Normal pro-`p` subgroups and kernels of maps onto finite groups -/

noncomputable section

universe u v w

namespace Langlands.Cohomology

section Kernel

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Q : Type v} [Group Q]

/-- A homomorphism from a topological group to a discrete group is continuous when its kernel
is open. -/
theorem continuous_of_isOpen_ker [TopologicalSpace Q] [DiscreteTopology Q] (f : G →* Q)
    (hf : IsOpen (f.ker : Set G)) : Continuous f := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one, nhds_discrete Q, Filter.tendsto_pure]
  exact hf.mem_nhds f.map_one

/-- A normal pro-`p` subgroup lies in the kernel of every surjective homomorphism with open
kernel onto a group whose normal `p`-subgroups are trivial. -/
theorem IsProPSubgroup.le_ker_of_normal {p : ℕ} {H : Subgroup G} [H.Normal]
    (hH : IsProPSubgroup p H) (f : G →* Q) (hf : IsOpen (f.ker : Set G))
    (hs : Function.Surjective f) (hQ : ∀ K : Subgroup Q, K.Normal → IsPGroup p K → K = ⊥) :
    H ≤ f.ker := by
  let : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  intro x hx
  have hm : H.map f = ⊥ :=
    hQ _ (Subgroup.Normal.map inferInstance f hs)
      (hH.isPGroup_map f (continuous_of_isOpen_ker f hf))
  have hfx : f x ∈ H.map f := ⟨x, hx, rfl⟩
  rw [hm] at hfx
  exact hfx

/-- Two surjective homomorphisms with open pro-`p` kernels onto groups without nontrivial
normal `p`-subgroups have the same kernel. -/
theorem IsProPSubgroup.ker_eq_ker {p : ℕ} {Q' : Type w} [Group Q'] {f : G →* Q}
    {f' : G →* Q'} (hk : IsProPSubgroup p f.ker) (hk' : IsProPSubgroup p f'.ker)
    (ho : IsOpen (f.ker : Set G)) (ho' : IsOpen (f'.ker : Set G))
    (hs : Function.Surjective f) (hs' : Function.Surjective f')
    (hQ : ∀ K : Subgroup Q, K.Normal → IsPGroup p K → K = ⊥)
    (hQ' : ∀ K : Subgroup Q', K.Normal → IsPGroup p K → K = ⊥) : f.ker = f'.ker :=
  le_antisymm (hk.le_ker_of_normal f' ho' hs' hQ') (hk'.le_ker_of_normal f ho hs hQ)

end Kernel

/-- In a product of copies of the unit group of a field of characteristic `p`, every
`p`-subgroup is trivial. -/
theorem eq_bot_of_isPGroup_units_pi {k : Type u} [Field k] {ι : Type v} (p : ℕ) [Fact p.Prime]
    [CharP k p] (K : Subgroup (ι → kˣ)) (hK : IsPGroup p K) : K = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨r, hr⟩ := hK.exists_pow_pow_eq_one (⟨x, hx⟩ : K)
  have hx' : x ^ p ^ r = 1 := congrArg (fun y : K => (y : ι → kˣ)) hr
  rw [Subgroup.mem_bot]
  funext i
  apply Units.ext
  have hr' : (x i : k) ^ (p ^ r * 1) = 1 := by
    have := congrArg (fun y : ι → kˣ => ((y i : kˣ) : k)) hx'
    simpa only [Pi.pow_apply, Units.val_pow_eq_pow_val, Pi.one_apply, Units.val_one,
      mul_one] using this
  have hd := (ExpChar.pow_prime_pow_mul_eq_one_iff p r 1 (x i : k)).mp hr'
  simpa only [pow_one, Pi.one_apply, Units.val_one] using hd

end Langlands.Cohomology
