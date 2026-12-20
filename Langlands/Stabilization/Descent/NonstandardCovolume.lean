import Langlands.Endoscopy.Nonstandard.DualCenterCoefficient
import Mathlib.Algebra.Module.ZLattice.Covolume

/-! # The lattice normalization in nonstandard Levi descent -/

open scoped Classical

namespace Langlands.Stabilization.Descent

open Langlands.Endoscopy.Nonstandard MeasureTheory Module

/-- The numerical part of MW VII.9.5 (1)–(2). The bases on the two sides are
indexed by the matched omitted orbits and the measures correspond under `j`. -/
def NonstandardCovolumeStatement : Prop :=
  ∀ {Γ I Ω : Type*} [Group Γ] [Finite Γ] [Finite I] [Fintype Ω]
    (D : DualCenterData Γ I Ω) (N : D.Clearing)
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasurableSpace E] [MeasurableSpace F] [BorelSpace E] [BorelSpace F]
    (μ : Measure E) (ν : Measure F) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (Λ₁ : Submodule ℤ E) (Λ₂ : Submodule ℤ F) [DiscreteTopology Λ₁] [DiscreteTopology Λ₂]
    [IsZLattice ℝ Λ₁] [IsZLattice ℝ Λ₂]
    (b₁ : Basis ↥(D.leviᶜ) ℤ Λ₁) (b₂ : Basis ↥(D.leviᶜ) ℤ Λ₂) (j : E ≃L[ℝ] F),
    MeasurePreserving j μ ν →
    (∀ u, j (b₁ u) = (D.b u : ℝ) • (b₂ u : F)) →
    let M := Λ₁.map (N.n • j.toLinearMap.restrictScalars ℤ)
    M ≤ Λ₂ ∧ M.toAddSubgroup.relIndex Λ₂.toAddSubgroup = Nat.card N.jHat.ker ∧
    ZLattice.covolume Λ₁ μ / ZLattice.covolume Λ₂ ν = (N.coefficient : ℝ)

end Langlands.Stabilization.Descent
