import Langlands.Geometry.LambdaAdicIntegralLevelPullbackComparison
import Langlands.Geometry.LambdaAdicIntegralTowerMilnorProof

/-!
# Integral λ-adic comparison on proper schemes
-/

noncomputable section

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open EtaleDerivedSections EtaleInverseImage EtaleDerivedGlobalPullback
open EtaleFrobeniusCorrespondenceLefschetz

attribute [local instance 30000] cohomologyPullbackReductionDerived

private theorem integralPushforwardComparison_of_milnor (milnor : IntegralTowerMilnorStatement.{u}) :
    IntegralPushforwardComparisonStatement.{u} := by
  intro k _ _ Ω _ _ _ 𝒪 _ _ _ _ _ _ K _ _ _ ℓ _ hℓ𝒪 hℓ P
  have : Fact (ringChar Ω).Prime := ⟨Algebra.ringChar_eq k Ω ▸ FiniteField.ringChar_prime k⟩
  have : Fact (ringChar Ω ≠ ℓ) := ⟨Algebra.ringChar_eq k Ω ▸ hℓ⟩
  intro hL hU
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  have hπ (X : SeparatedFiniteType Ω) [IsProper X.base.hom] (i : ℕ)
      (S : LisseSystems 𝒪 X.base.left) :
      IsIso (limit.post (S.obj ⋙ integralLevel P X.base.left)
        (DerivedCategory.singleFunctor _ 0 ⋙ integralPushforwardCohomology P X i)) :=
    milnor Ω ℓ 𝒪 K P X (S.obj ⋙ integralLevel P X.base.left)
      (epi_integralLevel_transition P X S) (finite_integralLevelCohomology P X hU S) i
  let iso (X : SeparatedFiniteType Ω) [IsProper X.base.hom] (i : ℕ) :=
    have : CompactSpace X.base.left := (quasiCompact_iff_compactSpace X.base.hom).1 inferInstance
    have : QuasiSeparatedSpace X.base.left := quasiSeparatedSpace_of_quasiSeparated X.base.hom
    integralTowerCohomologyIso P X i hU (hπ X i)
  refine ⟨{ iso := iso, pullback := ?_ }⟩
  intro X Y _ _ g _ i S T b
  have : CompactSpace X.base.left := (quasiCompact_iff_compactSpace X.base.hom).1 inferInstance
  have : QuasiSeparatedSpace X.base.left := quasiSeparatedSpace_of_quasiSeparated X.base.hom
  have : CompactSpace Y.base.left := (quasiCompact_iff_compactSpace Y.base.hom).1 inferInstance
  have : QuasiSeparatedSpace Y.base.left := quasiSeparatedSpace_of_quasiSeparated Y.base.hom
  exact integralTowerCohomologyIso_pullback_of_levels P g i hU (hπ X i) (hπ Y i)
    S T b.hom (fun n ↦ integralLevelCohomologyMap_pullback P g i (b.hom.app n))

/-- The proper integral comparison, using the canonical limit projection supplied
by the Milnor comparison. -/
theorem integralPushforwardComparisonStatement : IntegralPushforwardComparisonStatement.{u} :=
  integralPushforwardComparison_of_milnor integralTowerMilnor

end Langlands.Geometry.LambdaAdicRealization
