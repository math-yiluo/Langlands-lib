import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalOppositeWeakBranchFamily
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardCompactSectionCoefficient
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardCompactAt
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeakBranchScalar

/-! # The finite smooth weighted term at a compact Weyl branch -/

noncomputable section

set_option maxRecDepth 4096
set_option quotPrecheck false

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Plancherel
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.HarishChandraSchwartz.RationalSemistandard

open WeylComparison WeylOrbits WeylSections
open ActualCommonLeviV3 ActualCommonLeviCompactTensor UnramifiedOperatorFamily
open ActualConjugateLeviCoherence (LeviNormalization)
open DynamicOppositeStandardIntertwining
open Langlands.BruhatTits.SpecialCompact

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2
  ActualCommonLeviV3.leviLocallyCompact
  DynamicOppositeSquareIntegrableForm.leviSecondCountable
  LeviNormalization.normal LeviNormalization.quotientMeasurable
  LeviNormalization.quotientBorel LeviNormalization.quotientHaar LeviNormalization.quotientInversion

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {hG : IsConnectedReductive G}
  {p q : SemistandardSpectralIndex i} (rp : CocharacterPresentation hG p)
  (rq : CocharacterPresentation hG q) (m : LeviModel p) (m' : LeviModel q)
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))
  (Q : OrbitPacketData rp π)
  (hP : torusCentralizer i ≤ p.levi) (n : CompactLift (p := p) (q := q) hP Q.compact)
  (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice S} (hν : IsGenericCocharacter i ν)
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) Q.compact.toSubgroup)

set_option hygiene false in
local notation "χ" => rp.hom
set_option hygiene false in
local notation "ξ" => rq.hom
set_option hygiene false in
local notation "K" => Q.compact
set_option hygiene false in
local notation "g" => (compactPoint hP K n : rationalPoints G)
set_option hygiene false in
local notation "χg" => (χ ≫ (G.innerIso g).hom)
set_option hygiene false in
local notation "πg" => conjugateBase hP K n π
set_option hygiene false in
local notation "B" => dynamicInducing rq (πg).obj
set_option hygiene false in
local notation "d'" => CompactData.atMinimalIwasawa hG hi hν Q.isCompact hPK q
set_option hygiene false in
local notation "pK" => factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK ξ)
set_option hygiene false in
local notation "opK" => factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK
  (Dynamic.inverseCocharacter ξ))
set_option hygiene false in
local notation "ev" => compactPictureEvalOne (DynamicOppositeStandardIntertwining.decomposition ξ) K B
set_option hygiene false in
local notation "ev'" => compactPictureEvalOne (oppositeDecomposition ξ) K (B).contragredient
set_option hygiene false in
local notation "κ" => fun z => 1 * dynamicParameter m' rq z
set_option hygiene false in
local notation "θ" => conjugateCharacterEquiv hP K n m m'
set_option hygiene false in
local notation "coord" z:max => m'.unitaryCoordinates ((θ) z)

variable (Z : Subgroup (levi p)) [Z.Normal] (hZ : Z ≤ Subgroup.center (levi p))
  [MeasurableSpace (levi p ⧸ Z)] [BorelSpace (levi p ⧸ Z)]
  (quotientHaar : Measure (levi p ⧸ Z)) [quotientHaar.IsHaarMeasure]
  (hsq : IsSquareIntegrableModCentralSubgroup Z hZ π.obj.representation quotientHaar)
  (L : LeviNormalization ξ B)
  (hs : StandardIntertwining.CommonLeviSplitting.IsCommonLeviSplitting K χg ξ)
  (hKsplit : ∀ p : DynamicOppositeStandardIntertwining.parabolic ξ, (p : rationalPoints G) ∈ K →
    ((DynamicOppositeStandardIntertwining.decomposition ξ).projection p : rationalPoints G) ∈ K)
  (hOppKsplit : ∀ p : oppositeParabolic ξ, (p : rationalPoints G) ∈ K →
    ((oppositeDecomposition ξ).projection p : rationalPoints G) ∈ K)
  (Y : smoothOrbitSections m' d' πg)

set_option hygiene false in
local notation "pic" z:max => dynamicCompactSection m' d' rq πg Y z
set_option hygiene false in
local notation "mass" => (RationalPlancherelDensity.plancherelDensityConstant i rp.cocharacter K
  Q.isCompact : ℂ)
set_option hygiene false in
local notation "density" z:max => SourceForm.orbitDensity hG m rp π Z hZ quotientHaar hsq Q
  (discreteSeriesOrbitMap Z hZ quotientHaar m.normCharacters (discreteSeriesClass Z hZ quotientHaar π hsq) z)

include L hs hKsplit hOppKsplit in
set_option maxHeartbeats 6200000 in
/-- The two evaluations of the compact section, multiplied by the original
packet density, extend to a finite smooth family of inducing tensors. -/
theorem exists_weightedWeakBranchOfSection :
    ∃ (P : OppositeScalarData ξ Q.reflection Q.centralCharacters hG K Q.isCompact
        pK opK (B).contragredient)
      (U : Set (unitaryUnramifiedCharacters (normCharacters ξ))), IsOpen U ∧ Dense U ∧
      ∃ V : (Fin (rationalImageRank m'.scheme) → Circle) → CoefficientTensor B,
        V ∈ finiteSmoothFamilies _ _ ∧ ∀ z : unitaryUnramifiedCharacters m.normCharacters,
          (κ) (coord z) ∈ U →
          ∃ hz : (unitaryParameter ξ ((κ) (coord z)))⁻¹ ∈ P.forward.regularRegion,
            density z • TensorProduct.map ev ((ev').comp (P.forward.continuedOperator
              ⟨(unitaryParameter ξ ((κ) (coord z)))⁻¹, hz⟩)) (pic (coord z)) =
                mass • V (coord z) := by
  obtain ⟨P, hreg, hμ⟩ := exists_oppositeWeakBranchScalar rp rq m m' π Q hP n Z hZ quotientHaar hsq
    L hs pK opK hKsplit hOppKsplit
  let e := dynamicUnitaryCoordinates ξ rq.levi_eq m'
  have hκ : (κ) = e.symm := by
    funext z
    change 1 * SourceDensity.characterRestrict m' rq (m'.unitaryCoordinates.symm z) = e.symm z
    rw [one_mul, rq.characterRestrict_eq_dynamicCharacterEquiv_symm m']
    rfl
  have hcont : Continuous (κ) := hκ.symm ▸ e.symm.continuous
  have hLaurent (x : rationalPoints (parameterScheme ξ)) :
      IsSmoothFiniteTorusFunction (fun z =>
        unramifiedEvaluation (normCharacters ξ) x (unitaryParameter ξ ((κ) z))) := by
    rw [hκ]
    exact isSmoothFiniteTorusFunction_unitaryUnramified_evaluation
      (normCharacters ξ) e.toMulEquiv (dynamicUnitaryCoordinates_hasLaurent ξ rq.levi_eq m') x
  obtain ⟨U, hUo, hUd, V, hV, hcalc⟩ := exists_weightedOppositeCompactEvaluation ξ hG K
    Q.isCompact pK opK B Q.reflection Q.centralCharacters P L hreg (κ) hcont hLaurent
    (fun z => pic z) (dynamicCompactSection_mem_finiteSmoothFamilies m' d' rq πg Y)
  refine ⟨P, U, hUo, hUd, V, hV, fun z hz => ?_⟩
  obtain ⟨hz', h⟩ := hcalc (coord z) hz
  refine ⟨hz', ?_⟩
  have he : (κ) (coord z) = SourceDensity.characterRestrict m' rq ((θ) z) := by
    simp only [one_mul, dynamicParameter]
    exact congrArg (SourceDensity.characterRestrict m' rq)
      (m'.unitaryCoordinates.symm_apply_apply _)
  have hr : rationalUnitaryValue _ _ P.scalar⁻¹ hreg
        (SourceDensity.characterRestrict m' rq ((θ) z))⁻¹ =
      rationalUnitaryValue _ _ P.scalar⁻¹ hreg ((κ) (coord z))⁻¹ := by
    rw [he]
  rw [h, hμ z, hr]
  exact mul_smul _ _ _

end Langlands.HarishChandraSchwartz.RationalSemistandard
