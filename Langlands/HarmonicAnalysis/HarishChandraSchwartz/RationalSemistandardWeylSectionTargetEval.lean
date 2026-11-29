import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionTwist
import Langlands.Representation.Plancherel.ActualConjugateLeviTransportEval

/-! # Values of the target twist transport -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types true

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.Induction

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections

open WeylOrbits WeylComparison ActualConjugateLeviCoherence TranslatedCoefficientValue

attribute [local instance]
  rationalWeightsIsAffine rationalWeightsTopology rationalWeightsTopologicalGroup
  rationalWeightsT2Field rationalWeightsLocallyCompact rationalWeightsMeasurableSpace
  rationalWeightsBorelSpace rationalInducedSecondCountable rationalInducedT2
  rationalInducedNonarchimedean
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  LeviNormalization.normal LeviNormalization.quotientMeasurable
  LeviNormalization.quotientBorel LeviNormalization.quotientHaar LeviNormalization.quotientInversion

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : S.toGrp ⟶ G} {p q : SemistandardSpectralIndex i}
  (m : LeviModel p) (d : CompactData p) (d' : CompactData q)
  (hP : torusCentralizer i ≤ p.levi)
  (n : CompactLift (p := p) (q := q) hP d.compact)
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))
  {hG : IsConnectedReductive G}
  (r : CocharacterPresentation hG p) (r' : CocharacterPresentation hG q)
  (hK : d'.compact = d.compact)

set_option hygiene false in
local notation "χ" => r.hom
set_option hygiene false in
local notation "K" => d.compact
set_option hygiene false in
local notation "nK" => compactPoint hP K n
set_option hygiene false in
local notation "g" => (nK : rationalPoints G)
set_option hygiene false in
set_option quotPrecheck false in
local notation "χg" => (χ ≫ (G.innerIso g).hom)
set_option hygiene false in
local notation "P₁" => targetParabolic r r' d d' hP n hK
set_option hygiene false in
local notation "B" A:max => dynamicInducing r (A).val.obj
set_option hygiene false in
local notation "pUg" => ActualCommonLeviV3.unitaryParameter χg
set_option hygiene false in
local notation "zg" => ActualConjugateLeviV3.unitaryConjugateParameter χ g
set_option hygiene false in
local notation "Az" z:max => unitaryOrbitParameterRepresentative m.normCharacters π
  m.unitaryCoordinates.toMulEquiv z
set_option hygiene false in
local notation "A₀" => baseRepresentative m π
set_option hygiene false in
local notation "c" z:max => dynamicParameter m r z
set_option hygiene false in
local notation "Tz" z:max s:max => targetTwistEquiv m d hP n π r z s
set_option hygiene false in
local notation "TrT" z:max s:max =>
  representativeTransport χg hG K P₁ (zg (s * c z)) (zg s) (Tz z s)

/-- The target twist transport, read in the values of the actual fibers,
applies the product transport of the target twist equivalence. -/
theorem targetTransport_eval (z : Fin (rationalImageRank m.scheme) → Circle) (s)
    (W : ActualCommonLeviCoherence.fiber χg (conjugateRepresentation χ g (B (A₀))) K P₁
      (zg (s * c z)))
    (x : rationalPoints G × rationalPoints G) :
    fiberEval χg (P₁).cocharacter (P₁).centralizer_eq (conjugateRepresentation χ g (B (Az z)))
        (pUg (zg s)) ((TrT z s) W) x =
      productCoefficientLeviEquiv (Tz z s)
        (fiberEval χg (P₁).cocharacter (P₁).centralizer_eq (conjugateRepresentation χ g (B (A₀)))
          (pUg (zg (s * c z))) W x) :=
  representativeTransport_eval χg hG K P₁ (zg (s * c z)) (zg s) (Tz z s) W x

end Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections
