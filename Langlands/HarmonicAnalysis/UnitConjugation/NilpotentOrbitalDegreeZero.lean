import Langlands.HarmonicAnalysis.UnitConjugation.NilpotentOrbitalHomogeneityProof
import Langlands.HarmonicAnalysis.UnitConjugation.TraceFormPairing

/-! # The degree-zero nilpotent orbital distributions -/

namespace Langlands.HarmonicAnalysis.UnitConjugation

open MeasureTheory MeasureTheory.Measure Module Set
open scoped NNReal

set_option autoImplicit false

/-- The dimension difference between the algebra and the associative centralizer of
the point. For nilpotent points it is the square-dilation degree of orbital integrals. -/
noncomputable def nilpotentOrbitalDegree (F : Type*) [Field F] {A : Type*}
    [Ring A] [Algebra F A] (N : A) : ℕ :=
  finrank F A - finrank F (Subalgebra.centralizer F ({N} : Set A))

/-- Every nilpotent orbital distribution of a finite-dimensional semisimple algebra
has a degree for square dilation given by the codimension of the associative
centralizer. At degree zero the distribution is a scalar multiple of evaluation
at zero. -/
theorem exists_nilpotentOrbitalDegree
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (A : Type*) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace Aˣ] [BorelSpace Aˣ] :
    letI := IsModuleTopology.isTopologicalRing F A
    ∀ L ∈ nilpotentOrbitals A, ∃ d : ℕ,
      (∀ (t : Fˣ) (f : SchwartzBruhat A),
        L (scalarDilation (t ^ 2) f) = ((distribHaarChar F t : ℝ) : ℂ) ^ d * L f) ∧
      (d = 0 → ∃ b : ℂ, ∀ f : SchwartzBruhat A, L f = b * f 0) := by
  let := IsModuleTopology.isTopologicalRing F A
  rintro L ⟨N, hN, mQ, bQ, μG, hG, μH, hH, hright, ν, hν, hconv, rfl⟩
  let C := (Subalgebra.centralizer F ({N} : Set A)).toSubmodule
  refine ⟨nilpotentOrbitalDegree F N, ?_, ?_⟩
  · intro t f
    exact lieAlgebraNilpotentOrbitalHomogeneity F A N hN μG μH ν hν hconv t f
  · intro hd
    change finrank F A - finrank F C = 0 at hd
    have hC : C = ⊤ := Submodule.eq_top_of_finrank_eq
      (le_antisymm C.finrank_le (Nat.sub_eq_zero_iff_le.mp hd))
    have hcomm (y : A) : y * N = N * y := by
      have hy : y ∈ C := hC ▸ Submodule.mem_top
      exact ((mem_centralizer_singleton_iff (F := F)).mp hy).symm
    have hzero := eq_zero_of_isNilpotent_of_commute hN hcomm
    subst N
    exact ⟨ν.real Set.univ, orbitalDistribution_zero_apply ν hconv⟩

end Langlands.HarmonicAnalysis.UnitConjugation
