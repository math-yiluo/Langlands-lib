import Langlands.Stabilization.Local.Weighted.Expansions.CentralCharacterLift
import Langlands.Representation.MatrixCoefficient.ModuloCenter

/-! # Extension from the small Levi by the ambient centre -/

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v

/-- An operator implementing an ambient automorphism on a subgroup. -/
def ImplementsOn {H : Type u} [Group H] (S : Subgroup H)
    {V : Type v} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ S V)
    (α : H ≃* H) (A : V ≃ₗ[ℂ] V) : Prop :=
  ∀ x y : S, α x.val = y.val → ∀ v, A (σ x v) = σ y (A v)

/-- Extension by a smooth unitary character on the chosen central subgroup
preserves admissibility, irreducibility and the normalizer operators. -/
def CentralLeviStatement : Prop :=
  ∀ {H : Type u} [Group H] [TopologicalSpace H] [NonarchimedeanGroup H]
    [LocallyCompactSpace H] [SigmaCompactSpace H] [T2Space H]
    (Z M : Subgroup H) [(Z ⊔ M).FiniteIndex], Z ≤ Subgroup.center H →
    IsClosed (Z : Set H) → IsClosed (M : Set H) →
    IsOpen ((Z ⊔ M : Subgroup H) : Set H) ∧
    ∀ {V : Type v} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ M V),
    IsAdmissible σ → σ.IsIrreducible → UnitaryCentralCharacter σ →
    ∃ (χ : Z →* ℂˣ) (ρ : Representation ℂ ↥(Z ⊔ M) V),
      IsLocallyConstant (χ : Z → ℂˣ) ∧ (∀ z, ‖(χ z : ℂ)‖ = 1) ∧
      (∀ (z : Z) (m : M) (x : ↥(Z ⊔ M)), x.val = z.val * m.val →
        ∀ v, ρ x v = (χ z : ℂ) • σ m v) ∧
      IsAdmissible ρ ∧ ρ.IsIrreducible ∧ Nonempty (UnitaryCentralCharacter ρ) ∧
      ∀ (α : H ≃* H), (∀ z : Z, α z.val = z.val) → (∀ m : M, α m.val ∈ M) →
        ∀ A, ImplementsOn (Z ⊔ M) ρ α A ↔ ImplementsOn M σ α A

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.CentralLeviStatement
