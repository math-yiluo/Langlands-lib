import Langlands.Stabilization.Local.Weighted.Expansions.RationalSpace

/-! # Lattice classes and germs under a split torus isogeny -/

open Filter Topology Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u

/-- Pullback by a split torus isogeny, expressed by an inverse up to a
positive power. The two root sets use common denominator coordinates. -/
def IsogenyStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I K : Type) [Fintype I] [Fintype K]
    (ξ : Torus F I →* Torus F K) (ψ : Torus F K →* Torus F I) (d : ℕ),
    0 < d → Continuous ξ → Continuous ψ → (∀ a, ψ (ξ a) = a ^ d) → (∀ a, ξ (ψ a) = a ^ d) →
    map ξ (𝓝 1) = 𝓝 1 ∧ map ξ (atOne F I) = atOne F K ∧
    ∃ e : Germ (atOne F K) ℂ ≃ₗ[ℂ] Germ (atOne F I) ℂ,
      (∀ f, e (germ F K f) = germ F I (f ∘ ξ)) ∧
      ∀ (b : (K → ℤ) →ₗ[ℤ] (I → ℤ)) (B : (K → ℝ) →ₗ[ℝ] (I → ℝ)),
        Function.Injective B → (∀ m : K → ℤ, B (fun i => (m i : ℝ)) = fun j => (b m j : ℝ)) →
        Function.Injective (fun J : Submodule ℤ (K → ℤ) => J.map b) ∧
        ∀ (S : Finset (I → ℤ)) (S' : Finset (K → ℤ)),
          (∀ m ∈ S', b m ∈ S ∧ ∀ a, eval m (ξ a) = eval (b m) a) →
          ∀ (n : ℕ) (J : Submodule ℤ (K → ℤ)),
            (J ∈ classes S' n → J.map b ∈ classes S n) ∧
            (U F S' n J).map e.toLinearMap ≤ U F S n (J.map b) ∧
            ∀ N : ℕ, 0 < N → (rationalU F N S' n J).map e.toLinearMap ≤
              rationalU F N S n (J.map b)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.IsogenyStatement
