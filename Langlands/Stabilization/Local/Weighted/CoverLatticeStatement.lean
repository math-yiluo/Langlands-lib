import Langlands.Stabilization.Local.Weighted.Expansions.Isogeny

/-! # Lattices, logarithmic germs and class sums at a central covering -/

noncomputable section
open Classical Filter Langlands.Endoscopy.Weighted.LogGerm
namespace Langlands.Stabilization.Local.Weighted
open Expansions
universe u

/-- MW III.3.2, the identification of the spaces preceding (2), with
the corresponding change of variables in the integral and scaled class sums. -/
def CoverLatticeLaws : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I K : Type) [Fintype I] [Fintype K]
    (ξ : Torus F I →* Torus F K) (ψ : Torus F K →* Torus F I) (d : ℕ),
    0 < d → Continuous ξ → Continuous ψ → (∀ a, ψ (ξ a) = a ^ d) → (∀ a, ξ (ψ a) = a ^ d) →
    ∃ e : Germ (atOne F K) ℂ ≃ₗ[ℂ] Germ (atOne F I) ℂ,
      (∀ f, e (germ F K f) = germ F I (f ∘ ξ)) ∧
      ∀ (b : (K → ℤ) →ₗ[ℤ] (I → ℤ)) (B : (K → ℝ) →ₗ[ℝ] (I → ℝ)),
        Function.Injective B → (∀ m : K → ℤ, B (fun i => (m i : ℝ)) = fun j => (b m j : ℝ)) →
        ∀ (S : Finset (K → ℤ)), (∀ m ∈ S, ∀ a, eval m (ξ a) = eval (b m) a) →
          let T := S.image b
          ∀ n, Set.BijOn (fun J => Submodule.map b J) (classes S n) (classes T n) ∧
          ∀ J : Submodule ℤ (K → ℤ),
            basesIn T n (J.map b) = (basesIn S n J).image (fun D => D.image b) ∧
            (U F S n J).map e.toLinearMap = U F T n (J.map b) ∧
            (∀ N : ℕ, 0 < N →
              (rationalU F N S n J).map e.toLinearMap = rationalU F N T n (J.map b)) ∧
            ∀ (c : Finset (K → ℤ) → ℝ) (a : Finset (I → ℤ) → ℝ),
              (∀ D ∈ basesIn S n J, c D = a (D.image b)) →
              classSum F S n J c ∘ ξ = classSum F T n (J.map b) a ∧
              ∀ N : ℕ, 0 < N →
                e (germ F K (rationalClassSum F N S n J c)) =
                  germ F I (rationalClassSum F N T n (J.map b) a)

#check Langlands.Stabilization.Local.Weighted.CoverLatticeLaws
end Langlands.Stabilization.Local.Weighted
