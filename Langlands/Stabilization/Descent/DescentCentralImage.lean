import Langlands.Endoscopy.LocalDuality.AbelianH1
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Central classes in nonabelian first cohomology -/

namespace Langlands.Stabilization.Descent

open Endoscopy.TwistedConjugacy Endoscopy.StableOrbit Endoscopy.LocalDuality

universe u v w

/-- The continuous first cohomology of central coefficients maps injectively
modulo its kernel into pointed first cohomology. -/
def DescentCentralImageStatement : Prop :=
  ∀ (Γ : Type u) (Z : Type v) (I : Type w) [Group Γ] [TopologicalSpace Γ]
    [CommGroup Z] [Group I] [MulDistribMulAction Γ Z] [MulDistribMulAction Γ I]
    (j : Z →* I) (hj : ∀ (σ : Γ) (z : Z), j (σ • z) = σ • j z),
    (∀ z, j z ∈ Subgroup.center I) →
    let c := mapContinuousH1 j hj
    (∀ x y, c x = c y ↔ (c (y * x⁻¹)).val = neutral Γ I) ∧
    ∃ N : Subgroup (LocallyConstantH1 Γ Z),
      (∀ z, z ∈ N ↔ (c z).val = neutral Γ I) ∧
      ∃ e : (LocallyConstantH1 Γ Z ⧸ N) ↪ LocallyConstantH1 Γ I,
        (∀ z : LocallyConstantH1 Γ Z, e ↑z = c z) ∧ Set.range e = Set.range c

end Langlands.Stabilization.Descent
