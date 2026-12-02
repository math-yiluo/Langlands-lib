import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceRankInduction
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalProjectedLevelHeightComparisonProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalProjectedLevelOrbitFinitenessProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCompactHeightAdaptationProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalRankZeroOrbitFinitenessProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceFourierRankStep
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSpecialPacketCompact
import Langlands.Representation.Plancherel.ParabolicCharacterDecayProof

/-! # The simultaneous source-normalized rank induction -/

universe u uV

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

set_option maxRecDepth 4096 in
private theorem finiteProjectedLevels_of_rankStep
    (hstep : RationalSourceProjectedLevelRankStepStatement.{u, uV})
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
    (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice S} (hν : IsGenericCocharacter i ν)
    (hpositive : 0 < relativeRootRank i)
    {K : OpenSubgroup (rationalPoints G)} (hK : IsCompact (K : Set (rationalPoints G)))
    (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
    (hvertex : WeakExpansion.IsSpecialVertexCompact ν hi K)
    {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N)) (hρ : IsClosedSubgroup ρ)
    (horbits : RationalStrictlyLowerRankOrbitFinitenessStatement.{u, uV} (relativeRootRank i))
    (hfourier : RationalStrictlyLowerRankSourceFourierInjectivityStatement.{u, uV} (relativeRootRank i)) :
    RationalCuspidalProjectedLevelsFiniteAt hK hPK ρ := by
  obtain ⟨g, hg, hKg⟩ := rationalCompactHeightAdaptation F G N ρ hρ K.toSubgroup hK
  have hlevels := hstep F G hG S i hi ν hν hpositive K hK hPK hvertex
    N (ρ.conjugate g) hg hKg horbits hfourier
  intro T s hs muA _ χ H hH
  rw [rationalProjectedLevelHeightComparison hK hPK ρ (ρ.conjugate g) muA
    χ.val.toMonoidHom H.toSubgroup hρ hg]
  exact hlevels T s hs muA χ H hH

set_option maxRecDepth 4096 in
private theorem exactRankOrbitFiniteness_of_sourceProjectedLevels {n : ℕ} (hn : 0 < n)
    (hstep : RationalSourceProjectedLevelRankStepStatement.{u, uV})
    (horbits : RationalStrictlyLowerRankOrbitFinitenessStatement.{u, uV} n)
    (hfourier : RationalStrictlyLowerRankSourceFourierInjectivityStatement.{u, uV} n) :
    RationalExactRankDiscreteSeriesOrbitFinitenessStatement.{u, uV} n := by
  intro F _ _ _ _ G _ _ hG S i hi hrank
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let := hG.smooth
  let := hG.connectedSpace
  obtain ⟨ν, hν⟩ := hi.isSplitSubtorus.1.exists_genericCocharacter i
  obtain ⟨K, hK, hvertex, hprod, _⟩ := specialPacketCompact hi ν hG hν
  let hPK := isIwasawaPair_of_pointProductEqualities (hprod.2.2.1 ∅ (Set.empty_subset _))
  obtain ⟨N, ρ, hρ⟩ := exists_isClosedSubgroup_fin_succ G
  have hlevels := finiteProjectedLevels_of_rankStep hstep hG hi hν
    (by simpa only [hrank] using hn) hK hPK hvertex ρ hρ
    (by simpa only [hrank] using horbits) (by simpa only [hrank] using hfourier)
  exact rationalLocalOrbitFiniteness_of_finiteProjectedLevels hK hPK ρ hG hi hν hρ hlevels

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem sourceFourierInjectivity_succ_of_projectedLevels {n : ℕ} (hn : 0 < n)
    (hstep : RationalSourceProjectedLevelRankStepStatement.{u, uV})
    (horbits : RationalStrictlyLowerRankOrbitFinitenessStatement.{u, uV} n)
    (hfourier : RationalStrictlyLowerRankSourceFourierInjectivityStatement.{u, uV} n) :
    RationalStrictlyLowerRankSourceFourierInjectivityStatement.{u, uV} (n + 1) := by
  intro F _ _ _ _ G _ _ hG S i hi hlt
  let : IsAffineHom G.X.hom := hG.isAffineHom
  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | hrank
  · exact hfourier F G hG S i hi hlt
  · intro hG' S' i' hi' ν hν K hK hPK hvertex N _ ρ hρ hsw T a ha _ _ _ mu _ _ d hd hmu hT
    have hrank' : relativeRootRank i' = n :=
      (relativeRootRank_eq_of_maximalSplitTori hG i' i hi' hi).trans hrank
    have hbelow : RationalStrictlyLowerRankSourceFourierInjectivityStatement.{u, uV}
        (relativeRootRank i') := by simpa only [hrank'] using hfourier
    have hlevels := finiteProjectedLevels_of_rankStep hstep hG' hi' hν
      (by simpa only [hrank'] using hn) hK hPK hvertex ρ hρ
      (by simpa only [hrank'] using horbits) hbelow
    exact sourceFourierInjectivity_of_finiteProjectedLevels hK hPK ρ a ha mu d hG' hi' hν hρ
      hvertex hd hmu hbelow hsw hT hlevels

set_option maxRecDepth 4096 in
/-- Relative-rank induction with the published rank-zero base and the
finite projected level step at positive rank. -/
theorem rationalSourceRankInduction : RationalSourceRankInductionStatement.{u, uV} := by
  intro hstep n
  induction n with
  | zero =>
    refine ⟨rationalStrictlyLowerRankOrbitFiniteness_zero, ?_⟩
    intro F _ _ _ _ G _ _ hG S i hi hlt
    exact (Nat.not_lt_zero _ hlt).elim
  | succ n ih =>
    rcases n with _ | n
    · exact ⟨rationalStrictlyLowerRankOrbitFiniteness_one_iff.mpr
        rationalRankZeroDiscreteSeriesOrbitFiniteness,
        rationalStrictlyLowerRankSourceFourierInjectivity_one⟩
    · exact ⟨rationalStrictlyLowerRankOrbitFiniteness_succ_iff.mpr ⟨ih.1,
          exactRankOrbitFiniteness_of_sourceProjectedLevels (Nat.succ_pos n) hstep ih.1 ih.2⟩,
        sourceFourierInjectivity_succ_of_projectedLevels (Nat.succ_pos n) hstep ih.1 ih.2⟩

end Langlands.HarishChandraSchwartz
