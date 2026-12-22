import Langlands.Stabilization.Local.Weighted.Expansions.Coefficient
import Langlands.Endoscopy.Weighted.LogGermRigidity

/-! # Uniqueness across the lattice subsystems of a fixed rank -/

open Classical Filter Topology Langlands.Endoscopy.Weighted.LogGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w

/-- MW II.3.2, uniqueness at a fixed rank. `z` is the common contribution
of the proper Levi terms, `f` the function being expanded. The full lattice
indexes the original system, and a class indexes its own root subsystem. -/
def ExpansionUniquenessStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)), 0 ∉ S → ∀ d : Torus F I → ℝ, IsRadius d →
    (∃ B : ℝ, 0 < B ∧ ∀ᶠ a in 𝓝 1, d a ≤ B * coordinateRadius a) →
    ∀ (n : ℕ) (D : Type v) [AddCommGroup D] [Module ℂ D]
      (T : Submodule ℤ (I → ℤ) → Type w) [∀ J, AddCommGroup (T J)] [∀ J, Module ℂ (T J)]
      (r : ∀ J, T J →ₗ[ℂ] Module.Dual ℂ D)
      (f : ∀ J, D → T J → Torus F I → ℂ) (z : ∀ J, D → T J → Germ (atOne F I) ℂ),
      let A := insert ⊤ (classes S n)
      let C := fun J => classes (rootsIn S J) n
      let V := U F S n
      let Coeff := ∀ J K, D →ₗ[ℂ] (V K ⊗[ℂ] (D ⧸ testAnnihilator (r J)))
      let expands := fun ρ : Coeff => ∀ J ∈ A, ∀ γ t,
        ∃ g, Equivalent S d (f J γ t) g ∧ germ F I g = z J γ t +
          ∑ K ∈ C J, (testCoefficient (V K) (r J) (ρ J K γ) t).val
      ∀ x y : Coeff,
        (∀ J ∈ A, ∀ K ∈ C J, K < J → ∃ h : testAnnihilator (r K) ≤ testAnnihilator (r J),
          projectCoefficient (V K) h ∘ₗ x K K = x J K ∧
          projectCoefficient (V K) h ∘ₗ y K K = y J K) →
        expands x → expands y → ∀ J ∈ A, ∀ K ∈ C J, x J K = y J K

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.ExpansionUniquenessStatement
