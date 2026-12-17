import Langlands.Endoscopy.Weighted.TameOperator

/-! # Finite unramified actions in common residue coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open LocalGalois.Separable

universe u v w

/-- Compatibility of two maps on absolute and residue Galois groups,
tested by restriction to the framed field. -/
def TameFrame.MatchesQuotient {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} (B : TameFrame A) {Γ : Type w} [Group Γ]
    (π : Gal(SeparableClosure F/F) →* Γ) (π₀ : Gal(AlgebraicClosure k/k) →* Γ) : Prop :=
  ∀ (g : Gal(SeparableClosure F/F)) (τ : TameOperator k) (σ : Gal(B.tameField/F)),
    τ.Realizes B σ → (∀ x : B.tameField, g x.val = (σ x).val) → π g = π₀ τ.gamma

/-- Finite continuous unramified quotients correspond in both directions.
The target group is kept fixed, including the choice of quotient map. -/
def TameQuotientStatement : Prop :=
  ∀ {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} (B : TameFrame A) {Γ : Type w} [Group Γ] [Finite Γ],
    (∀ π : Gal(SeparableClosure F/F) →* Γ, Function.Surjective π →
      IsOpen (π.ker : Set Gal(SeparableClosure F/F)) → separableInertia F ≤ π.ker →
      ∃! π₀ : Gal(AlgebraicClosure k/k) →* Γ, Function.Surjective π₀ ∧
        IsOpen (π₀.ker : Set Gal(AlgebraicClosure k/k)) ∧ B.MatchesQuotient π π₀) ∧
    (∀ π₀ : Gal(AlgebraicClosure k/k) →* Γ, Function.Surjective π₀ →
      IsOpen (π₀.ker : Set Gal(AlgebraicClosure k/k)) →
      ∃! π : Gal(SeparableClosure F/F) →* Γ, Function.Surjective π ∧
        IsOpen (π.ker : Set Gal(SeparableClosure F/F)) ∧ separableInertia F ≤ π.ker ∧
        B.MatchesQuotient π π₀)

end Langlands.Endoscopy.Weighted
