import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalVanishing

/-! # Density away from the central translates of the nilpotent cone -/

namespace Langlands.HarmonicAnalysis

open MeasureTheory UnitConjugation

/-- Harish-Chandra's Corollary 3.10 for the Lie algebra of `GL₁(A)`, under the induction
hypothesis of Theorem 3.1 for all smaller-dimensional semisimple algebras. -/
def LieAlgebraDensityOffCentralNilpotentStatement.{u, v} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A],
    (∀ (B : Type v) [Ring B] [Algebra F B] [FiniteDimensional F B] [IsSemisimpleRing B],
      Module.finrank F B < Module.finrank F A → RegularOrbitalDensityFor F B) →
    ∀ [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace Aˣ] [BorelSpace Aˣ],
      haveI := IsModuleTopology.isTopologicalRing F A
      ∀ f : SchwartzBruhat A, RegularOrbitalVanishing F A f →
        (∀ Z ∈ Subalgebra.center F A, ∀ X : A, IsNilpotent (X - Z) → f X = 0) →
        ∀ T : Distribution A, IsConjugationInvariant T → T f = 0

end Langlands.HarmonicAnalysis
