import Langlands.Stabilization.Local.Weighted.Expansions.Lattice
import Langlands.Stabilization.Local.Weighted.RationalCharacter
import Langlands.Endoscopy.Weighted.LogGermRigidity

/-! # Clearing the denominators of the rational roots near one -/

open Filter Topology Langlands.LocalField Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u

/-- Pullback by a common power preserves both the almost everywhere germ and
power-saving equivalence. A rational root with that denominator becomes its
integral numerator in the new coordinates. -/
def PowerChartStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (N : ℕ), 0 < N →
    let P := fun t : Torus F I => t ^ N
    let A := residueNormalizedAbsoluteValue F
    map P (𝓝 1) = 𝓝 1 ∧ map P (atOne F I) = atOne F I ∧
    (∃ e : Germ (atOne F I) ℂ ≃ₗ[ℂ] Germ (atOne F I) ℂ,
      ∀ f, e (germ F I f) = germ F I (f ∘ P)) ∧
    (∀ m : I → ℤ, ∀ᶠ t in 𝓝 1,
      rationalEval F (fun i => (m i : ℚ) / N) (P t) = (eval m t : F)) ∧
    (∀ᶠ t in 𝓝 1, coordinateRadius (P t) = A (N : F) * coordinateRadius t) ∧
    ∀ d : Torus F I → ℝ, IsRadius d → IsRadius (d ∘ P) ∧
      ∀ (S : Finset (I → ℤ)) (f g : Torus F I → ℂ),
        Equivalent S d f g ↔ Equivalent S (d ∘ P) (f ∘ P) (g ∘ P)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.PowerChartStatement
