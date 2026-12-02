import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceSynthesisReduction
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceRankStepFromInputs
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceRankInductionProof

/-! # Proof of the reduction to the source wave-packet inputs -/

universe u uV

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

/-- The four source wave-packet inputs give orbit finiteness and the zero
case of Fourier inversion at the source normalization in every rank. -/
theorem rationalSourceRank_of_synthesisInputs
    (h : RationalSourceSynthesisInputsStatement.{u, uV}) (n : ℕ) :
    RationalStrictlyLowerRankOrbitFinitenessStatement.{u, uV} n ∧
      RationalStrictlyLowerRankSourceFourierInjectivityStatement.{u, uV} n :=
  rationalSourceRankInduction (rationalSourceProjectedLevelRankStep_of_synthesisInputs h) n

set_option maxRecDepth 4096 in
/-- The four source wave-packet inputs give a degree-zero operator at every
special-vertex compact and adapted closed height of every connected
reductive group. -/
theorem rationalSourceDegreeZeroOperator_of_synthesisInputs_allRanks
    (h : RationalSourceSynthesisInputsStatement.{u, uV})
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
    (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice S} (hν : IsGenericCocharacter i ν)
    {K : OpenSubgroup (rationalPoints G)} (hK : IsCompact (K : Set (rationalPoints G)))
    (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
    (hvertex : WeakExpansion.IsSpecialVertexCompact ν hi K)
    {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N)) (hρ : IsClosedSubgroup ρ)
    (hKρ : K.toSubgroup ≤ rationalHeightSubgroup (F := F) ρ) :
    ∃ P : RationalSchwartzSpace hK hPK ρ →ₗ[ℂ] RationalSchwartzSpace hK hPK ρ,
      IsRationalDegreeZeroOperator hK hPK ρ (RationalDynamicSource.ambientHaar K hK) P :=
  rationalSourceDegreeZeroOperator_of_synthesisInputs h hG hi hν hK hPK hvertex ρ hρ hKρ
    (rationalSourceRank_of_synthesisInputs h _).1 (rationalSourceRank_of_synthesisInputs h _).2

/-- The reduction of the rank induction and of the degree-zero operator to
the four source wave-packet inputs. -/
theorem rationalSourceSynthesisReduction : RationalSourceSynthesisReductionStatement.{u, uV} :=
  fun h => ⟨rationalSourceRank_of_synthesisInputs h,
    fun _ _ _ _ _ _ _ _ hG _ _ hi _ hν _ hK hPK hvertex _ _ ρ hρ hKρ =>
      rationalSourceDegreeZeroOperator_of_synthesisInputs_allRanks h hG hi hν hK hPK hvertex
        ρ hρ hKρ⟩

end Langlands.HarishChandraSchwartz
