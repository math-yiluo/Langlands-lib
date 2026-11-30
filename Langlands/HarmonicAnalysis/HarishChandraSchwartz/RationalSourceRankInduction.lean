import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalProjectedLevelOrbitFiniteness
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceFourierRank
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalOrbitFinitenessByRank

/-! # Relative-rank induction at source normalization -/

universe u uV

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
open Langlands.Aubert.General Langlands.GroupScheme

namespace Langlands.HarishChandraSchwartz

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology

/-- The local projected-level finiteness step at positive rank. The induction
hypotheses concern orbit finiteness and the zero case of Fourier inversion on
strictly smaller ranks at the specified source normalization. -/
def RationalSourceProjectedLevelRankStepStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
  ∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (i : S.toGrp ⟶ G)
    (hi : IsMaximalSplitTorus i) (ν : cocharacterLattice S), IsGenericCocharacter i ν →
    0 < relativeRootRank i →
  ∀ (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
    (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup),
    WeakExpansion.IsSpecialVertexCompact ν hi K →
  ∀ (N : ℕ) [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N)), IsClosedSubgroup ρ →
    K.toSubgroup ≤ rationalHeightSubgroup (F := F) ρ →
    RationalStrictlyLowerRankOrbitFinitenessStatement.{u, uV} (relativeRootRank i) →
    RationalStrictlyLowerRankSourceFourierInjectivityStatement.{u, uV} (relativeRootRank i) →
    RationalCuspidalProjectedLevelsFiniteAt hK hPK ρ

/-- The positive-rank projected-level step suffices for orbit finiteness and
source Fourier injectivity through all ranks. -/
def RationalSourceRankInductionStatement : Prop :=
  RationalSourceProjectedLevelRankStepStatement.{u, uV} →
    ∀ n, RationalStrictlyLowerRankOrbitFinitenessStatement.{u, uV} n ∧
      RationalStrictlyLowerRankSourceFourierInjectivityStatement.{u, uV} n

end Langlands.HarishChandraSchwartz
