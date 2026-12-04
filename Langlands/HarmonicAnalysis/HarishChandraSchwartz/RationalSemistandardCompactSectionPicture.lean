import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardCompactSectionCoefficient
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeakBranchComparison
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalDynamicWeakJacquetCompactEval

/-! # The compact picture of a dynamic compact section -/

noncomputable section

set_option maxRecDepth 4096

universe u uV uP

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Aubert.General Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections

open WeylComparison (dynamicInducing)
open ActualCommonLeviV3 (unitaryParameter)
open ActualCommonLeviTensor (twistObject)
open ActualConjugateLeviCoherence (LeviNormalization)

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  ActualCommonLeviV3.parabolicLocallyCompact ActualCommonLeviV3.radicalLocallyCompact
  LeviNormalization.normal LeviNormalization.quotientMeasurable
  LeviNormalization.quotientBorel LeviNormalization.quotientHaar LeviNormalization.quotientInversion

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {hG : IsConnectedReductive G}
  {p : SemistandardSpectralIndex i}
  (m : LeviModel p) (d : CompactData p) (r : CocharacterPresentation hG p)
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))
  (v : smoothOrbitSections m d π)
  (D : LeviNormalization r.hom (dynamicInducing r π.obj))

local instance sectionPictureParabolicLocallyCompact (p₀ : SemistandardSpectralIndex i) :
    LocallyCompactSpace (parabolic p₀) := (isClosed_parabolic p₀).locallyCompactSpace

set_option hygiene false in
local notation "Az[" z "]" => unitaryOrbitParameterRepresentative m.normCharacters π
  m.unitaryCoordinates.toMulEquiv z
set_option hygiene false in
local notation "Bz" => twistObject r.hom (unitaryParameter r.hom (chartUnitaryParameter m r z))
  (dynamicInducing r π.obj)

include D in
set_option maxHeartbeats 4200000 in
/-- If an ambient coefficient tensor has the intrinsic orbit coefficient of a
literal smooth section at a unitary character, then the fixed dynamic
compact chart of the section is the compact picture of that tensor. -/
theorem dynamicCompactSection_eq_compactCellCoefficientPicture
    (z : unitaryUnramifiedCharacters m.normCharacters)
    (hPK : ∀ g : rationalPoints G,
      ∃ x : DynamicOppositeStandardIntertwining.parabolic r.hom, ∃ k : d.compact,
        g = (x : rationalPoints G) * (k : rationalPoints G))
    (hB : (Bz).IsAdmissible)
    (ρ : SmoothRep.{0, u, uP} ℂ (rationalPoints G))
    (E : ρ.representation.Equiv ((normalizedInductionFunctor
      (DynamicOppositeStandardIntertwining.decomposition r.hom)
      (DynamicOppositeStandardIntertwining.radical_isClosed r.hom)).obj (Bz)).representation)
    (hirr : ((normalizedInductionFunctor
      (DynamicOppositeStandardIntertwining.decomposition r.hom)
      (DynamicOppositeStandardIntertwining.radical_isClosed r.hom)).obj (Bz)).IsIrreducible)
    (w : CoefficientTensor ρ)
    (hw : CompactInduction.coefficientMap (decomposition p) (isClosed_radical p)
      (Az[m.unitaryCoordinates z]).val.obj d.compact d.isCompact (isClosed_parabolic p)
      d.projection_continuous d.factorization_mem
      (RationalSemistandard.ambient_modularCharacter hG)
      (RationalSemistandard.parabolic_modularCharacter hG m r d)
      (Az[m.unitaryCoordinates z]).val.property.2 (v.val (Az[m.unitaryCoordinates z])) =
      coefficientTensorMap ρ w) :
    dynamicCompactSection m d r π v (m.unitaryCoordinates z) =
      RationalDynamicSource.compactCellCoefficientPicture r.hom hG d.compact d.isCompact hPK
        (dynamicInducing r π.obj) (unitaryParameter r.hom (chartUnitaryParameter m r z)) hB ρ E w := by
  apply RationalDynamicSource.compactCellCoefficientPicture_eq_of_coefficient r.hom hG d.compact
    d.isCompact hPK (dynamicInducing r π.obj) (unitaryParameter r.hom (chartUnitaryParameter m r z))
    hB ρ E hirr w
  have h := coefficientMap_dynamicCompactSection m d r π v D (m.unitaryCoordinates z)
  refine Eq.trans ?_ (h.trans hw)
  rfl

include D in
/-- The compact-picture identity in the form in which its data usually
arrive: the section is read through a representative equal to `π`. -/
theorem dynamicCompactSection_eq_compactCellCoefficientPicture_of_eq
    (z : unitaryUnramifiedCharacters m.normCharacters)
    (hPK : ∀ g : rationalPoints G,
      ∃ x : DynamicOppositeStandardIntertwining.parabolic r.hom, ∃ k : d.compact,
        g = (x : rationalPoints G) * (k : rationalPoints G))
    (hB : (Bz).IsAdmissible)
    (ρ : SmoothRep.{0, u, uP} ℂ (rationalPoints G))
    (E : ρ.representation.Equiv ((normalizedInductionFunctor
      (DynamicOppositeStandardIntertwining.decomposition r.hom)
      (DynamicOppositeStandardIntertwining.radical_isClosed r.hom)).obj (Bz)).representation)
    (hirr : ((normalizedInductionFunctor
      (DynamicOppositeStandardIntertwining.decomposition r.hom)
      (DynamicOppositeStandardIntertwining.radical_isClosed r.hom)).obj (Bz)).IsIrreducible)
    (w : CoefficientTensor ρ)
    (π₁ : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p)) (hπ : π₁ = π)
    (v₁ : smoothOrbitSections m d π₁) (hv : HEq v₁ v)
    (hw : CompactInduction.coefficientMap (decomposition p) (isClosed_radical p)
      (unitaryOrbitParameterRepresentative m.normCharacters π₁ m.unitaryCoordinates.toMulEquiv
        (m.unitaryCoordinates z)).val.obj d.compact d.isCompact (isClosed_parabolic p)
      d.projection_continuous d.factorization_mem
      (RationalSemistandard.ambient_modularCharacter hG)
      (RationalSemistandard.parabolic_modularCharacter hG m r d)
      (unitaryOrbitParameterRepresentative m.normCharacters π₁ m.unitaryCoordinates.toMulEquiv
        (m.unitaryCoordinates z)).val.property.2
      (v₁.val (unitaryOrbitParameterRepresentative m.normCharacters π₁
        m.unitaryCoordinates.toMulEquiv (m.unitaryCoordinates z))) =
      coefficientTensorMap ρ w) :
    dynamicCompactSection m d r π v (m.unitaryCoordinates z) =
      RationalDynamicSource.compactCellCoefficientPicture r.hom hG d.compact d.isCompact hPK
        (dynamicInducing r π.obj) (unitaryParameter r.hom (chartUnitaryParameter m r z)) hB ρ E w := by
  subst hπ
  cases hv
  exact dynamicCompactSection_eq_compactCellCoefficientPicture m d r _ _ D z hPK hB ρ E hirr w hw

end Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections
