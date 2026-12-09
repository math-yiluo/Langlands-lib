import Langlands.Covering.CentralCoverStandardConstantTermComposition

/-! # Composition of standard constant terms on a topological covering group -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Set
open scoped BigOperators CategoryTheory.MonObj Classical ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Langlands.Covering.CentralCover.CoverStandardRadicalLifts

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints AdelicSubgroupPoints
  StandardConstantTerm StandardParabolicFamily WeightedSiegel ConstantTermComposition
  HarishChandraDecomposition LeftCosetSpace

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {𝓕 : StandardParabolicFamily F G}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {σ : AdelicGroupPoints.rationalSubgroup F G →* E} (hσ : IsRationalLift π σ)
  (j : CoverStandardRadicalLifts 𝓕 π σ)

/-- Composition of standard constant terms for a covering by a topological group. -/
def CoverTopologicalStandardConstantTermCompositionStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  j.CoverStandardConstantTermCompositionStatement

/-- The two constant terms compose to the constant term of the intersection index. -/
theorem coverTopologicalStandardConstantTermComposition :
    j.CoverTopologicalStandardConstantTermCompositionStatement :=
  j.coverStandardConstantTermComposition

end Langlands.Covering.CentralCover.CoverStandardRadicalLifts
