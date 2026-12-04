import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalOppositeWeakScalarTransport
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardDynamicInductionEquiv
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardPacketScalar

/-! # The source density in the dual parameter of a semistandard Weyl branch -/

noncomputable section

set_option maxRecDepth 4096
set_option quotPrecheck false

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Plancherel
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.HarishChandraSchwartz.RationalSemistandard

open WeylComparison WeylOrbits WeylSections
open ActualConjugateLeviCoherence (LeviNormalization)
open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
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

set_option hygiene false in
local notation "χ" => rp.hom
set_option hygiene false in
local notation "ξ" => rq.hom
set_option hygiene false in
local notation "K" => Q.compact
set_option hygiene false in
local notation "gK" => compactPoint hP K n
set_option hygiene false in
local notation "g" => (gK : rationalPoints G)
set_option hygiene false in
local notation "χg" => (χ ≫ (G.innerIso g).hom)
set_option hygiene false in
local notation "hχg" => conjugateAnchor_eq hP K n χ rp.levi_eq
set_option hygiene false in
local notation "hc" => rq.levi_eq.trans (hχg).symm
set_option hygiene false in
local notation "A" => SmoothRep.pullback rp.literalLeviHomeomorph π.obj
set_option hygiene false in
local notation "Ag" => conjugateRepresentation χ g (A)
set_option hygiene false in
local notation "B₁" => changeRepresentation χg ξ hc (Ag)
set_option hygiene false in
local notation "πg" => conjugateBase hP K n π
set_option hygiene false in
local notation "B" => dynamicInducing rq (πg).obj
set_option hygiene false in
local notation "M" => parameterScheme ξ
set_option hygiene false in
local notation "hM" => parameterScheme_isConnectedReductive ξ hG

variable (Z : Subgroup (levi p)) [Z.Normal] (hZ : Z ≤ Subgroup.center (levi p))
  [MeasurableSpace (levi p ⧸ Z)] [BorelSpace (levi p ⧸ Z)]
  (quotientHaar : Measure (levi p ⧸ Z)) [quotientHaar.IsHaarMeasure]
  (hsq : IsSquareIntegrableModCentralSubgroup Z hZ π.obj.representation quotientHaar)
  (L : LeviNormalization ξ B)
  (hs : StandardIntertwining.CommonLeviSplitting.IsCommonLeviSplitting K χg ξ)
  (hPK : ∀ x : rationalPoints G, ∃ p : DynamicOppositeStandardIntertwining.parabolic ξ, ∃ k : K,
    x = (p : rationalPoints G) * (k : rationalPoints G))
  (hOppK : ∀ x : rationalPoints G, ∃ p : oppositeParabolic ξ, ∃ k : K,
    x = (p : rationalPoints G) * (k : rationalPoints G))
  (hKsplit : ∀ p : DynamicOppositeStandardIntertwining.parabolic ξ, (p : rationalPoints G) ∈ K →
    ((DynamicOppositeStandardIntertwining.decomposition ξ).projection p : rationalPoints G) ∈ K)
  (hOppKsplit : ∀ p : oppositeParabolic ξ, (p : rationalPoints G) ∈ K →
    ((oppositeDecomposition ξ).projection p : rationalPoints G) ∈ K)

include L hs hKsplit hOppKsplit in
set_option maxHeartbeats 6200000 in
/-- On each Weyl branch the source density is the fixed Plancherel constant
times the inverse canonical scalar for the target smooth dual at the inverse
of the conjugated parameter. -/
theorem exists_oppositeWeakBranchScalar :
    ∃ (P : OppositeScalarData ξ Q.reflection Q.centralCharacters hG K Q.isCompact
      hPK hOppK (B).contragredient) (hreg : RationalFunctionUnitaryRegular M hM P.scalar⁻¹),
      ∀ z : unitaryUnramifiedCharacters m.normCharacters,
        SourceForm.orbitDensity hG m rp π Z hZ quotientHaar hsq Q
          (discreteSeriesOrbitMap Z hZ quotientHaar m.normCharacters (discreteSeriesClass Z hZ quotientHaar π hsq) z) =
        (RationalPlancherelDensity.plancherelDensityConstant i rp.cocharacter K Q.isCompact : ℂ) *
          rationalUnitaryValue M hM P.scalar⁻¹ hreg
            ((SourceDensity.characterRestrict m' rq) (conjugateCharacterEquiv hP K n m m' z))⁻¹ := by
  have hPKg : ∀ x : rationalPoints G, ∃ p : DynamicOppositeStandardIntertwining.parabolic χg,
      ∃ k : K, x = (p : rationalPoints G) * (k : rationalPoints G) := by
    have h := conjugate_parabolic_mul_compact χ g K Q.factorization
    rwa [RationalDynamicSource.conjugateCompact_eq_self g K (gK).property] at h
  have hOppKg : ∀ x : rationalPoints G, ∃ p : oppositeParabolic χg, ∃ k : K,
      x = (p : rationalPoints G) * (k : rationalPoints G) := by
    have h := conjugate_oppositeParabolic_mul_compact χ g K Q.oppositeFactorization
    rwa [RationalDynamicSource.conjugateCompact_eq_self g K (gK).property] at h
  let e := (leviConjugation χ g).symm.trans rp.literalLeviHomeomorph
  obtain ⟨Pg⟩ : Nonempty (OppositeScalarData χg Q.reflection Q.centralCharacters hG K Q.isCompact
      hPKg hOppKg Ag) :=
    OppositeScalarData.nonempty_pullback Q.reflection Q.centralCharacters Q.isCompact
      hPKg hOppKg e π.obj π.property.1 Z hZ quotientHaar hsq
  obtain ⟨hAg, hlf⟩ := OppositeScalarData.admissible_finiteLength_pullback e π.obj π.property.1
    Z hZ quotientHaar hsq
  obtain ⟨P₁⟩ : Nonempty (OppositeScalarData ξ Q.reflection Q.centralCharacters hG K Q.isCompact
      hPK hOppK B₁) :=
    OppositeScalarData.nonempty_pullback Q.reflection Q.centralCharacters Q.isCompact
      hPK hOppK ((leviChange χg ξ hc).symm.trans e) π.obj π.property.1 Z hZ quotientHaar hsq
  obtain ⟨h₁, hv₁⟩ := Q.oppositeScalarData.reciprocalValue_conjugateChange
    gK ξ hc hs hPKg hOppKg hPK hOppK Pg P₁ hAg hlf Q.inverseRegular
  let E : (B).representation.Equiv (B₁).representation :=
    (dynamicInducingPullbackEquiv rq (πg).obj).trans
      (dynamicConjugateInducingEquiv rp rq hP K n π.obj)
  obtain ⟨PB⟩ := OppositeScalarData.nonempty Q.reflection Q.centralCharacters Q.isCompact
    hPK hOppK B L.irreducible L.center L.central L.quotientMeasure L.squareIntegrable
  have hB := P₁.scalar_eq_of_equiv E.symm PB
  have hregB : RationalFunctionUnitaryRegular M hM PB.scalar⁻¹ := by
    simpa only [hB] using h₁
  have hcof := compactOpenCofinal_of_nonarchimedean (DynamicOppositeStandardIntertwining.levi ξ)
  let : MeasurableSpace (DynamicOppositeStandardIntertwining.levi ξ ⧸
      Subgroup.center (DynamicOppositeStandardIntertwining.levi ξ)) := borel _
  let : BorelSpace (DynamicOppositeStandardIntertwining.levi ξ ⧸
      Subgroup.center (DynamicOppositeStandardIntertwining.levi ξ)) := ⟨rfl⟩
  let b := squareIntegrableCentralSubgroupForm L.center L.central hcof
    (DynamicOppositeHermitianAdjunctionProof.levi_modularCharacter_eq_one ξ hG)
    L.irreducible L.quotientMeasure L.squareIntegrable
  have hd := HarishChandraSchwartz.IsSquareIntegrableModCentralSubgroup.smoothContragredient
    L.center L.central L.quotientMeasure hcof L.squareIntegrable
  have hirrd : (B).contragredient.IsIrreducible :=
    (SmoothRep.isIrreducible_contragredient_iff hcof B L.squareIntegrable.1).mpr L.irreducible
  obtain ⟨Pd⟩ := OppositeScalarData.nonempty Q.reflection Q.centralCharacters Q.isCompact
    hPK hOppK (B).contragredient hirrd L.center L.central L.quotientMeasure hd
  obtain ⟨hregd, hvald⟩ := PB.reciprocalValue_contragredient L.squareIntegrable.1 b
    hKsplit hOppKsplit Pd hregB
  refine ⟨Pd, hregd, fun z => ?_⟩
  rw [Q.orbitDensity_orbitMap_eq_scalar m Z hZ quotientHaar hsq z, hvald]
  have hparam := characterRestrict_conjugateChange m rp rq m' hP K n z
  rw [rationalUnitaryValue_congr M hM (congrArg (fun x => x⁻¹) hB) hregB h₁, ← hparam,
    hv₁]

end Langlands.HarishChandraSchwartz.RationalSemistandard
