import Langlands.ClassFieldTheory.Local.UnramifiedIntegerAlgebra
import Mathlib.RingTheory.Smooth.Fiber

/-! # Finite freeness and étaleness of unramified integer algebras -/

set_option autoImplicit false

open ValuativeRel

namespace Langlands.ClassFieldTheory.Local

universe u v

/-- The compatible integer rings of an unramified local field extension form a finite free
étale algebra. -/
theorem unramifiedIntegerAlgebra
    (K : Type u) (L : Type v)
    [Field K] [TopologicalSpace K] [ValuativeRel K] [IsNonarchimedeanLocalField K]
    [Field L] [TopologicalSpace L] [ValuativeRel L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] :
    UnramifiedIntegerAlgebra K L := by
  intro hcont hRamification
  let _ := localIntegerAlgebra_finite K L hcont
  have hMaximalIdeal := map_maximalIdeal_eq_localRamificationFactor K L
  rw [hRamification, pow_one] at hMaximalIdeal
  let _ : Algebra.FormallyUnramified 𝒪[K] 𝒪[L] :=
    Algebra.FormallyUnramified.of_map_maximalIdeal hMaximalIdeal
  let _ : Algebra.FinitePresentation 𝒪[K] 𝒪[L] :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact ⟨inferInstance, inferInstance, Algebra.Etale.of_formallyUnramified_of_flat⟩

end Langlands.ClassFieldTheory.Local
