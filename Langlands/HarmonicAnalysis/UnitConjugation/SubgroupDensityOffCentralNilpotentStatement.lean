import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupRegularOrbitalDensityStatement

/-! # The off-cone step of subgroup orbital density -/

namespace Langlands.HarmonicAnalysis

open MeasureTheory UnitConjugation

/-- Smaller-algebra density implies that every large-subgroup invariant distribution
annihilates tests with regular subgroup orbital vanishing that vanish on the central
translates of the nilpotent cone. -/
def LieAlgebraSubgroupDensityOffCentralNilpotentStatement.{u, v} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A],
    (∀ (B : Type v) [Ring B] [Algebra F B] [FiniteDimensional F B] [IsSemisimpleRing B],
      Module.finrank F B < Module.finrank F A → SubgroupRegularOrbitalDensityFor F (A := B)) →
    ∀ [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace Aˣ] [BorelSpace Aˣ],
      haveI := IsModuleTopology.isTopologicalRing F A
      ∀ (Γ : Subgroup Aˣ), IsOpen (Γ : Set Aˣ) → Γ.FiniteIndex → commutator Aˣ ≤ Γ →
        ∀ f : SchwartzBruhat A, RegularSubgroupOrbitalVanishing F Γ f →
          (∀ Z ∈ Subalgebra.center F A, ∀ X : A, IsNilpotent (X - Z) → f X = 0) →
          ∀ T : Distribution A, IsSubgroupConjugationInvariant Γ T → T f = 0

end Langlands.HarmonicAnalysis
