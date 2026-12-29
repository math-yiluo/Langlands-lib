import Langlands.LocalField.SmallUnitRoots
import Langlands.ClassFieldTheory.Local.Galois

/-! # Algebraic descent across a topological abelianization using small roots -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC

open Filter
open scoped Topology

variable {G A C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CommGroup A] [TopologicalSpace A] [CommGroup C]
  (U : Subgroup G) (hU : IsOpen (U : Set G)) (q : U →ₜ* A)
  (N : A →ₜ* A) (f : G →* C) (β : A →* C)
  (hf : ∀ x : U, f x = β (q x))
  (hN : ∀ x : U, (x : G) ∈ (commutator G).topologicalClosure → N (q x) = 1)
  {d : ℕ} (hd : LocalField.HasSmallRoots d A) (hβ : ∀ a, N a = 1 → β a ^ d = 1)

include hU hf hN hd hβ in
/-- Control on the norm kernel suffices for an abstract homomorphism to annihilate
the closed commutator. No topology is needed on the target. -/
theorem closedCommutator_le_ker_of_norm :
    (commutator G).topologicalClosure ≤ f.ker := by
  have hsmall : ∀ᶠ a in 𝓝 (1 : A), N a ^ d = 1 → N a = 1 :=
    ((show Tendsto N (𝓝 1) (𝓝 1) by simpa using N.continuous.tendsto 1).eventually hd.1)
  have hp := hd.2 {a | N a ^ d = 1 → N a = 1} hsmall
  have hq : Tendsto q (𝓝 1) (𝓝 1) := by simpa using q.continuous.tendsto 1
  obtain ⟨V, hV, ho, hv⟩ := mem_nhds_iff.mp (hq hp)
  have hV' : Subtype.val '' V ∈ 𝓝 (1 : G) :=
    (hU.isOpenMap_subtype_val _ ho).mem_nhds ⟨1, hv, rfl⟩
  intro x hx
  obtain ⟨y, hy, z, hz, he⟩ := mem_closure_iff_nhds_one.mp hx _ hV'
  have hz' : (z : G) ∈ (commutator G).topologicalClosure := by
    rw [he]
    exact (commutator G).topologicalClosure.div_mem
      ((commutator G).le_topologicalClosure hy) hx
  obtain ⟨a, ha, heq⟩ := hV hz
  change a ^ d = q z at heq
  have hNa : N a = 1 := ha (by rw [← map_pow, heq, hN z hz'])
  have hzero : f z = 1 := by rw [hf, ← heq, map_pow, hβ a hNa]
  rw [he, map_div, div_eq_one] at hzero
  exact hzero.symm.trans (Abelianization.commutator_subset_ker f hy)

/-- Descend a homomorphism through the closed commutator under the small-root criterion. -/
def normDescent : TopologicalAbelianization G →* C :=
  QuotientGroup.lift _ f (closedCommutator_le_ker_of_norm U hU q N f β hf hN hd hβ)

@[simp] theorem normDescent_apply (x : G) :
    normDescent U hU q N f β hf hN hd hβ (LocalClassField.abelianizationProjection G x) =
      f x := rfl

end Langlands.Endoscopy.TorusLLC
