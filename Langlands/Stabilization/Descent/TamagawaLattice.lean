import Mathlib.Algebra.Module.ZLattice.Covolume

/-! # The invariant character index and the dual covolumes in MW VII.7.14 -/

namespace Langlands.Stabilization.Descent

open MeasureTheory Module

universe u v w

/-- Equation (7) and the dual lattice index for two successive character
restrictions, allowing torsion in the intermediate character group. -/
def TamagawaLatticeStatement : Prop :=
  ∀ (A M B : Type u) [AddCommGroup A] [AddCommGroup M] [AddCommGroup B]
    (f : A →+ M) (r : M →+ B) [Finite r.ker] [r.range.FiniteIndex]
    (ι : Type v) [Fintype ι] (_a : Basis ι ℤ A) (_b : Basis ι ℤ B)
    (E : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (LG LH : Submodule ℤ E) [DiscreteTopology LG] [IsZLattice ℝ LG]
    [DiscreteTopology LH] [IsZLattice ℝ LH]
    (j : Dual ℤ A ≃ₗ[ℤ] LG) (k : Dual ℤ B ≃ₗ[ℤ] LH),
    Function.Injective (r.comp f) →
    (∀ y, (j ((r.comp f).toIntLinearMap.dualMap y) : E) = (k y : E)) →
    let x := (Nat.card r.ker : ℝ) / r.range.index
    ZLattice.covolume LH μ = (r.comp f).range.index * ZLattice.covolume LG μ ∧
    x * ZLattice.covolume LH μ = f.range.index * ZLattice.covolume LG μ

end Langlands.Stabilization.Descent
