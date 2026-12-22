import Langlands.Stabilization.Local.Weighted.Expansions.BasisSum
import Langlands.Stabilization.Local.Weighted.ModifiedRho

/-! # Locality of the signed covolumes for a lattice subsystem -/

open Classical Langlands.GMFamily

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w z

/-- Restricting the centralizer roots by a lattice of characters preserves the
rank-one groups, the projected modified coefficients on that lattice, and all
the signed covolumes occurring in its class. -/
def WeightRestrictionStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (a : Submodule ℝ E) (R : Finset E), 0 ∉ R →
    ∀ (I : Type) [Fintype I] (X : (I → ℤ) →ₗ[ℤ] a) (J : Submodule ℤ (I → ℤ))
      {G : Type v} [Group G] (M : Subgroup G) (U : E → Subgroup G)
      {K : Type w} [NontriviallyNormedField K]
      (V : E → Type z) [∀ β, NormedAddCommGroup (V β)] [∀ β, NormedSpace K (V β)]
      (tests : ∀ β : R, RankOneTest K (multipleGroup M R U β.val) E (V β.val)),
      let Q := R.filter fun β => restrictedRoot a β ∈ J.map X
      (∀ β ∈ Q, multipleGroup M Q U β = multipleGroup M R U β ∧
        oppositeRootGroup Q U β = oppositeRootGroup R U β) ∧
      ∃ tests' : ∀ β : Q, RankOneTest K (multipleGroup M Q U β.val) E (V β.val),
        ∀ u : M,
        let ρ := modifiedRho (V := fun β : R => V β.val) M R U tests u a
        let ρ' := modifiedRho (V := fun β : Q => V β.val) M Q U tests' u a
        (∀ α ∈ J, ρ' (X α) = ρ (X α)) ∧
        ∀ (S : Finset (I → ℤ)) (n : ℕ) (B : Finset (I → ℤ)), B ∈ basesIn S n J →
          basisWeight (fun α => innerₗ a (X α)) (fun α => ρ' (X α)) B =
            basisWeight (fun α => innerₗ a (X α)) (fun α => ρ (X α)) B

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.WeightRestrictionStatement
