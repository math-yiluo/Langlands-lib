import Langlands.Stabilization.Local.Weighted.GermInduction

/-! # From induction of integrals to induction of their germ expansions -/

open Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Weighted

universe a b c u v

/-- The common induction step of MW II.2.11–13. The top and bottom indices
represent the small Levi `R` and the ambient group `G`, respectively. -/
def GermInductionLaws : Prop :=
  ∀ (Λ : Type a) [SemilatticeInf Λ] [OrderTop Λ] [OrderBot Λ] [Fintype Λ]
    (E : Type b) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type c) [CommGroup H] (D : GermLeviInterval Λ E H) (stable : Bool),
    (stable = true → ∀ p l k, p ≤ k → l ≤ k →
      descentD (D.space ⊥) (D.space k) (D.space p) (D.space l) ≠ 0 →
      D.center k = D.center p ⊔ D.center l) →
    ∀ (m : Λ) (T : Λ → Tests.{u,v}) (s : ∀ l k, (T l).Q →ₗ[ℂ] (T k).Q)
      (J g : ∀ l k, Dist (T k) →ₗ[ℂ] Dist (T l)) (F : Filter (Dist (T ⊤)))
      (N : Filter (T ⊥).Index) [FiniteDimensional ℂ (LocalTests (T ⊥) N)],
      let c := D.coeff stable
      let X := D.induced stable T s g m
      let γm := fun γ => (s m ⊤).dualMap γ
      J ⊥ ⊥ = LinearMap.id → (∀ l k, ¬ l ≤ k → J l k = 0) →
      (∀ᶠ γ in F, J ⊥ m (γm γ) = ∑ l, c ⊥ ⊤ m l • (s ⊥ l).dualMap (J l ⊤ γ)) →
      (∀ f : (T ⊥).Q, ∀ᶠ γ in F, J ⊥ m (γm γ) f = ∑ p, J ⊥ p (g p m (γm γ)) f) →
      (∀ l, c ⊥ ⊤ m l ≠ 0 → ∀ f : (T l).Q, ∀ᶠ γ in F,
        J l ⊤ γ f = ∑ k, J l k (g k ⊤ γ) f) →
      (∀ p k, c p ⊤ m k ≠ 0 → ∀ᶠ γ in F,
        J ⊥ p ((s p k).dualMap (g k ⊤ γ)) = ∑ l, c ⊥ k p l • (s ⊥ l).dualMap (J l k (g k ⊤ γ))) →
      (∀ p, p ≠ ⊥ → ∀ᶠ γ in F, g p m (γm γ) = X p γ) →
      (∀ γ, g ⊥ m (γm γ) ∈ geometricAt (T ⊥) N) → (∀ γ, X ⊥ γ ∈ geometricAt (T ⊥) N) →
      ∀ᶠ γ in F, g ⊥ m (γm γ) = X ⊥ γ

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.GermInductionLaws
