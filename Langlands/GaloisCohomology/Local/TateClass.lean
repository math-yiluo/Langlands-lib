import Langlands.Cohomology.Tate.FreeTensorCupStatement
import Langlands.GaloisCohomology.Local.FiniteInvariant

/-! # The finite relative fundamental class satisfies the Tate conditions -/

namespace Langlands.GaloisCohomology.Local

open ClassFieldTheory.Local

universe u

/-- The finite invariant and its restriction law give the subgroup hypotheses
for Tate–Nakayama with arbitrary free coefficients. -/
def LocalTateClassStatement : Prop :=
  FiniteInvariantStatement.{u} →
  ∀ (F E K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [Field K] [Algebra F E] [Algebra F K]
    [Algebra E K] [IsScalarTower F E K] [IsSepClosure F K]
    [FiniteDimensional F E] [IsGalois F E] [Fintype (E ≃ₐ[F] E)]
    (a : relativeCohomology F E 2), IsFiniteFundamentalClass F E K a →
      Tate.IsTateClass (unitsRepresentation F E) a

end Langlands.GaloisCohomology.Local
