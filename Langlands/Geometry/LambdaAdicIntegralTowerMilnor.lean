import Langlands.Geometry.LambdaAdicProperComparisonReduction

/-! # The Milnor comparison for integral pro-étale cohomology -/

universe u
set_option autoImplicit false

namespace Langlands.Geometry.LambdaAdicRealization
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleFrobeniusCorrespondenceLefschetz
open EtaleInverseImage EtaleTorsorTrace Langlands.Shimura.Coefficients

attribute [local instance 30000] cohomologyPullbackReductionDerived

/-- The projection comparison for a tower of integral module objects with epimorphic
transitions and finite cohomology at every level. -/
def IntegralTowerMilnorStatement : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]
    (𝒪 K : Type u) [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
    (P : CoefficientPresentation ℓ 𝒪 K) (X : SeparatedFiniteType Ω),
    ∀ D : ℕᵒᵖ ⥤ Mod (Sheaf (Scheme.ProEt.topology X.base.left) Ab.{u + 1})
        (integralRing P X.base.left),
      (∀ n : ℕ, Epi (D.map (homOfLE n.le_succ).op)) →
      let H := fun j : ℕ => DerivedCategory.singleFunctor _ 0 ⋙ integralPushforwardCohomology P X j
      (∀ (n : ℕᵒᵖ) (j : ℕ), Finite ((H j).obj (D.obj n))) →
        ∀ i : ℕ, IsIso (limit.post D (H i))

#check @IntegralTowerMilnorStatement
end Langlands.Geometry.LambdaAdicRealization
