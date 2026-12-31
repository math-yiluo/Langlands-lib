import Langlands.GroupScheme.SplitCentralizerRankStatement
import Langlands.GroupScheme.Rational.QuasiSplitAdaptedSplitTorus
import Langlands.GroupScheme.Rational.QuasiSplitMaximalTorusCentralizerProof
import Langlands.GroupScheme.Rational.TorusCentralizerQuasiSplit
import Langlands.GroupScheme.Rational.MaximalSplitTorusSubgroup
import Langlands.GroupScheme.Rational.SplitTorusCentralizerReductiveProof
import Langlands.GroupScheme.Rational.RelativeRankAssembly
import Langlands.GroupScheme.SimplyConnected.CoverPreimageToolkit
import Langlands.GroupScheme.SubgroupFunctor.CentralizerBaseChange

/-! # Computing split rank inside a split torus centralizer -/

universe u
open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

/-- Use a common maximal split torus for the rank comparison and identify
its two centralizers by factoring the ambient centralizer inclusion. -/
theorem splitCentralizerRank : SplitCentralizerRankStatement.{u} := by
  intro k _ G hG S hS i M j hj
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : Smooth G.X.hom := hG.smooth
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hM := splitTorusCentralizerReductive k G hG S i hS M j hj
  obtain ⟨ν, hν⟩ := hS.exists_cocharacter_centralizer i
  obtain ⟨A, a, ha, _, _, hle⟩ :=
    exists_maximalSplitTorus_through_cocharacter (CommGroupScheme.groupHom ν ≫ i)
  rw [hν] at hle
  have hjc : IsClosedSubgroup j := by
    apply Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_centralizer
      (CommGroupScheme.groupHom ν ≫ i)
    rwa [hν]
  obtain ⟨b, hb, hbj⟩ := ha.exists_lift hj hjc ((range_le_torusCentralizer a).trans hle)
  constructor
  · exact (splitRank_eq_splitTorusRank_of_conjugacyStatement maximalSplitTorusConjugacy hM b hb).trans
      (splitRank_eq_splitTorusRank_of_conjugacyStatement maximalSplitTorusConjugacy hG a ha).symm
  intro hq
  obtain ⟨A₀, a₀, C, c₀, ha₀, hc₀, _, hC⟩ := quasiSplitTorusCentralizerExistence k G hq
  obtain ⟨g, e, he⟩ := (maximalSplitTorusConjugacy k G hG).1 A₀ A a₀ a ha₀ ha
  have hc := hc₀.torusCentralizer_of_iso_square e (G.innerIso g) he
  let c := c₀ ≫ (G.innerIso g).hom
  have hin : SubgroupFunctor.range c ≤ torusCentralizer i := by
    rw [show SubgroupFunctor.range c = torusCentralizer a from hc.2]
    exact hle
  let f := hj.factorHom c hin
  have hf : f ≫ j = c := hj.factorHom_comp c hin
  have hrep := hj.comap_of_comp hc f hf
  let : Mono j.hom.hom := hj.1
  rw [← hbj, torusCentralizer_comp_comap_of_mono] at hrep
  exact ha.isSplitSubtorus.1.isQuasiSplit_of_torusCentralizer hM b f hrep hC

end Langlands.GroupScheme
