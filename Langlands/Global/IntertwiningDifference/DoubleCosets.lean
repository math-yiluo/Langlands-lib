import Langlands.Global.AdelicEisensteinConstantTermStatement

/-! # Replacing one double coset representative -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G P Q : GroupScheme (Spec (CommRingCat.of F))} {q : Q ⟶ G} {p : P ⟶ G}

/-- Replacing the representative of one double coset `Q(F) v_{j₀} P(F)` by another point `n` of
the same double coset gives again a family of double coset representatives, indexed by
`Unit ⊕ {j // j ≠ j₀}`. -/
theorem IsDoubleCosetRepresentatives.replace {I : Type*}
    {v : I → (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)}
    (hv : IsDoubleCosetRepresentatives F q p v) (j₀ : I)
    (n : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
    (hn : ∃ x ∈ rationalImage F q, ∃ y ∈ rationalImage F p,
      innerAdelicPoint F G n = x * innerAdelicPoint F G (v j₀) * y) :
    IsDoubleCosetRepresentatives F q p
      (Sum.elim (fun _ : Unit => n) (fun j : {j // j ≠ j₀} => v j)) := by
  obtain ⟨x₀, hx₀, y₀, hy₀, hn⟩ := hn
  -- membership in the double coset of `n` is membership in that of `v j₀`
  have hiff : ∀ z : AdelicGroupPoints F G,
      (∃ x ∈ rationalImage F q, ∃ y ∈ rationalImage F p,
        z = x * innerAdelicPoint F G n * y) ↔
      (∃ x ∈ rationalImage F q, ∃ y ∈ rationalImage F p,
        z = x * innerAdelicPoint F G (v j₀) * y) := by
    intro z
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      refine ⟨x * x₀, Subgroup.mul_mem _ hx hx₀, y₀ * y, Subgroup.mul_mem _ hy₀ hy, ?_⟩
      rw [hn]
      group
    · rintro ⟨x, hx, y, hy, rfl⟩
      refine ⟨x * x₀⁻¹, Subgroup.mul_mem _ hx (Subgroup.inv_mem _ hx₀), y₀⁻¹ * y,
        Subgroup.mul_mem _ (Subgroup.inv_mem _ hy₀) hy, ?_⟩
      rw [hn]
      group
  intro z hz
  obtain ⟨j, hj, huniq⟩ := hv z hz
  by_cases hj₀ : j = j₀
  · subst hj₀
    refine ⟨Sum.inl (), (hiff z).mpr hj, ?_⟩
    rintro (⟨⟩ | ⟨k, hk⟩) hmem
    · rfl
    · exact absurd (huniq k hmem) hk
  · refine ⟨Sum.inr ⟨j, hj₀⟩, hj, ?_⟩
    rintro (⟨⟩ | ⟨k, hk⟩) hmem
    · exact absurd (huniq j₀ ((hiff z).mp hmem)).symm hj₀
    · have := huniq k hmem
      subst this
      rfl

end Langlands.Global.AdelicGroupPoints
