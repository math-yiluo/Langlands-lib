import Langlands.Representation.Hecke.SphericalCharacterBound
import Langlands.Representation.Hecke.SphericalBuilding
import Langlands.BruhatTits.Cartan.HyperspecialModelTorusCartanReduction
import Langlands.BruhatTits.IntegralModels.SimplyConnectedZeroPoints
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.Rational.SmallSplitRankNormOneMap
import Langlands.GroupScheme.Rational.IsotropicRootSubgroupGenerationProof
import Langlands.GroupScheme.Rational.StandardCocharacterProof
import Langlands.AlgebraicGeometry.PointTopology.RationalPointHaarProof
import Langlands.Representation.Plancherel.RationalTwistStabilizer
import Langlands.Representation.Aubert.General.RationalReductiveUnimodularityProof
import Langlands.Representation.Unitary.CentralQuotientForm
import Langlands.Group.GL.LeviCentralQuotientMeasure
import Langlands.Representation.CuspidalSupport.UniformAdmissibilityProof

/-! # Unboundedness of split spherical characters for the square norm -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Hecke

/-- No complex character of the hyperspecial corner satisfies a uniform square-norm bound
for a nontrivial split simply connected group. -/
theorem splitSphericalCharacterUnbounded : SplitSphericalCharacterUnboundedStatement.{u} := by
  intro F _ _ _ _ G hG hs hn M hM K hK hKM ν hν _ χ C
  have hred := hG.isSemisimple.isConnectedReductive
  let := hred.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let := hred.smooth
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let : MeasurableSpace (rationalPoints G) := borel (rationalPoints G)
  let : BorelSpace (rationalPoints G) := ⟨rfl⟩
  let : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  let : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  let : TotallyDisconnectedSpace (rationalPoints G) :=
    rationalPoint_totallyDisconnectedSpace_of_localField F G.X
  let : SecondCountableTopology (rationalPoints G) := rationalPoint_secondCountableTopology F G
  let : NonarchimedeanGroup (rationalPoints G) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let : ν.IsMulRightInvariant := Haar.isMulRightInvariant_of_modularCharacter_eq_one
    (Aubert.General.RationalPointFamily.rationalReductiveUnimodularity F G hred
      standardCocharacter) ν
  let : ν.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant ν
  obtain ⟨D, hD, x, g, hx, hKx, _⟩ := BruhatTits.Cartan.exists_datum_special_modelHom hred M hM
  have hm : IsMaximalTorus D.base.i := by
    obtain ⟨T, t, hT, ht⟩ := hs
    obtain ⟨a, e, he⟩ := (maximalSplitTorusConjugacy F G hred).1 D.base.S T D.base.i t
      D.base.isMaximalSplitTorus (ht.isMaximalSplitTorus hT)
    exact (IsMaximalTorus.comp_iso_iff D.base.i (G.innerIso a)).mp (he.symm ▸ ht.iso_comp e)
  have hne := hG.isSemisimple.relativeRoots_nonempty
    (not_isAnisotropic_of_hasSplitMaximalTorus_of_hasNontrivialPoints hred hs hn)
    D.base.isMaximalSplitTorus
  have hfix : (D.base.fixer (D.base.apartmentMap x)).map (MulAut.conj g).toMonoidHom ≤
      K.toSubgroup := by
    rw [hKM, hKx]
    rintro _ ⟨y, hy, rfl⟩
    apply D.base.conj_mem_compactStabilizer g
    refine D.base.mem_compactStabilizer.mpr ⟨?_, D.base.mem_fixer.mp hy⟩
    let := BruhatTits.IntegralModels.rationalCharacters_subsingleton_of_isSemisimple
      hG.isSemisimple
    apply (Plancherel.mem_rationalCommonNormKernel G y).mpr
    intro φ
    rw [Subsingleton.elim φ 0, rationalCharacterEval_zero, map_one]
  obtain ⟨d⟩ := SphericalTranslation.building_data D.base hD.affineRootSystem.apartmentAxioms
    hm hne hx g K hK hfix ν
  exact SphericalTranslation.unbounded d
    (CuspidalSupport.rationalPointsIrreducibleAdmissible F G hred) χ C

end Langlands.Hecke
