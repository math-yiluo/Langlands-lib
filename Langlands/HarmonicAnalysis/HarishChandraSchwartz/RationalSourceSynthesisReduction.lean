import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceSynthesisInputs
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceFourierRank
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalOrbitFinitenessByRank
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCuspidalUnitKernel

/-! # Reduction of the rank induction and of the degree-zero operator to the source wave-packet inputs -/

universe u uV

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace

/-- A degree-zero operator exists on the Schwartz space of every connected
reductive group at every special-vertex compact, its mass-one Haar measure
and every closed height whose integral subgroup contains the compact. -/
def RationalSourceDegreeZeroOperatorExistenceStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
  ∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (i : S.toGrp ⟶ G)
    (hi : IsMaximalSplitTorus i) (ν : cocharacterLattice S), IsGenericCocharacter i ν →
  ∀ (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
    (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup),
    WeakExpansion.IsSpecialVertexCompact ν hi K →
  ∀ (N : ℕ) [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N)), IsClosedSubgroup ρ →
    K.toSubgroup ≤ rationalHeightSubgroup (F := F) ρ →
    ∃ P : RationalSchwartzSpace hK hPK ρ →ₗ[ℂ] RationalSchwartzSpace hK hPK ρ,
      IsRationalDegreeZeroOperator hK hPK ρ (RationalDynamicSource.ambientHaar K hK) P

/-- The four source wave-packet inputs give, in every relative rank, orbit
finiteness and the zero case of Fourier inversion at the source
normalization, and the degree-zero operator of VIII.2 at every special-vertex
compact. -/
def RationalSourceSynthesisReductionStatement : Prop :=
  RationalSourceSynthesisInputsStatement.{u, uV} →
    (∀ n, RationalStrictlyLowerRankOrbitFinitenessStatement.{u, uV} n ∧
      RationalStrictlyLowerRankSourceFourierInjectivityStatement.{u, uV} n) ∧
    RationalSourceDegreeZeroOperatorExistenceStatement.{u}

end Langlands.HarishChandraSchwartz
