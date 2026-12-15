import Langlands.Representation.RealReductive.AdjointEndNormed

open Module Langlands.RealReductive.AdjointEnd
set_option autoImplicit false
namespace Langlands.RealReductive

universe u v
attribute [local instance] normedRing normedAlgebra completeSpace

/-- Coordinate scales for a bounded flag, affine gallery parameters and toral
entries with inverse controls. The product records the exact variable factors. -/
def CartanCoordinateScalesStatement (A : Type u) [NormedRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] (L : Type v) [AddCommGroup L] [Module ℂ L] [FiniteDimensional ℂ L] :
    Prop :=
  let E := Module.End ℂ L
  ∀ (S : Set Eˣ), IsCompact S → ∀ (m k r d : ℕ) (a : Basis (Fin (finrank ℂ L)) ℂ L)
    (φ : Fin m → Fin m → A →ₗ[ℝ] ℂ) (b : E →ₗ[ℂ] L)
    (j : Fin k → Fin (finrank ℂ L)) (σ : Fin d ≃ Fin k ⊕ Fin k ⊕ Fin r)
    (B c : ℝ), 0 ≤ B → 0 < c →
    ∃ (C : ℝ) (D : ℕ), 1 ≤ C ∧ (∀ K ∈ S, ‖LinearMap.det K.val‖ ≤ C) ∧
      ∀ (n : ℕ) (u : Aˣ) (M K N T : Eˣ) (p : Fin k → ℂ) (δ : Fin r → ℂ),
        let X := Real.exp (B * (n + 1 : ℝ))
        ‖u.val‖ ≤ X → ‖(u⁻¹).val‖ ≤ X → ‖M.val‖ ≤ X → ‖(M⁻¹).val‖ ≤ X →
        K ∈ S → N ∈ S → K * T = M * K → (∀ i, ‖p i‖ ≤ c * (1 + ‖T.val‖)) →
        (∀ t, (∃ i, δ t = a.repr (T.val (a i)) i ∧
            δ t * a.repr ((T⁻¹).val (a i)) i = 1) ∨
          ∃ i l, δ t = φ i l u.val ∧ 1 ≤ (m : ℝ) * ‖φ l i (u⁻¹).val‖ * ‖δ t‖) →
        ∃ s : Fin d → ℝ, (∀ i, 0 < s i) ∧
          (∀ i, |Real.log (s i)| ≤ D * (n + 1 : ℝ)) ∧
          (∀ i, ‖(Sum.elim (fun l => -a.repr (b N.val) (j l)) (Sum.elim p δ) ∘ σ) i‖ ≤ s i) ∧
          (∏ i, s i) = C ^ k * (∏ i, max 1 ‖p i‖) * (∏ t, ‖δ t‖)

end Langlands.RealReductive
