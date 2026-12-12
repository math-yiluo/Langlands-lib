import Langlands.ClassFieldTheory.Local.LocalFieldIntegerExtension
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Étale integer algebras of unramified local field extensions -/

set_option autoImplicit false

open ValuativeRel

namespace Langlands.ClassFieldTheory.Local

universe u v

/-- A finite compatible extension of local fields of ramification factor one induces a finite
free étale algebra on the given rings of integers. -/
def UnramifiedIntegerAlgebra
    (K : Type u) (L : Type v)
    [Field K] [TopologicalSpace K] [ValuativeRel K] [IsNonarchimedeanLocalField K]
    [Field L] [TopologicalSpace L] [ValuativeRel L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] : Prop :=
  Continuous (algebraMap K L) → localRamificationFactor K L = 1 →
    Module.Finite 𝒪[K] 𝒪[L] ∧ Module.Free 𝒪[K] 𝒪[L] ∧ Algebra.Etale 𝒪[K] 𝒪[L]

end Langlands.ClassFieldTheory.Local
