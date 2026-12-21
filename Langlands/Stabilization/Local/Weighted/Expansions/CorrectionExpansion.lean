import Langlands.Stabilization.Local.Weighted.CorrectionLimit

/-! # Inverting the corrected estimates on the split torus -/

open Classical Langlands.GMFamily Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v

/-- MW II.3.2(3) from the row estimates of II.1.7(12), in the equivalence relation
of II.3.1. In each entry one induces inside the root system of the upper Levi. -/
def CorrectionExpansionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)) (d : Torus F I → ℝ), IsRadius d →
    ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
      ∀ (q : a → ℝ) (χ : a → I → ℤ), (∀ α ∈ (restrictedRoots a R).erase 0, χ α ∈ S) →
      ∀ (c : Submodule ℝ E → ℂ) (f : Submodule ℝ E → Torus F I → ℂ),
        let r := fun t => correctionFamily a (fun α => q α • α) (perturbationBase a F χ t)
        let roots := fun K : Submodule ℝ E => R.filter fun β => restrictedRoot K β = 0
        (∀ L ∈ leviSpaces R a, Equivalent S d (fun _ => c L) (fun t =>
          ∑ K ∈ leviSpaces R L,
            familyZeroValue (roots K) L (inducedFamily (roots K) L a (r t)) * f K t)) →
        Equivalent S d (f a) (fun t => ∑ L ∈ leviSpaces R a,
          (-1 : ℂ) ^ (Module.finrank ℝ a - Module.finrank ℝ L) *
            leviCorrection R a L (r t) * c L)

end Langlands.Stabilization.Local.Weighted.Expansions
