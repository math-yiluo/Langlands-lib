import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardInvariantComparison
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardDynamicNormalization
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketFourier

/-! # The Weyl section comparison data at a common source compact -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel
open Langlands.BruhatTits.SpecialCompact

namespace Langlands.HarishChandraSchwartz.RationalSemistandard

open InvariantComparison WeylOrbits WeylComparison WeylSections
open ActualConjugateLeviCoherence (LeviNormalization)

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
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}

section Inducing

variable {p : SemistandardSpectralIndex i} {hG : IsConnectedReductive G}
  (r : CocharacterPresentation hG p)

/-- The dynamic inducing object of an intrinsic representation is its pullback
along the literal identification of the two Levi subgroups; the comparison is
the identity of the carrier. -/
def pullbackDynamicInducingEquiv (A : SmoothRep.{0, u, uV} ℂ (levi p)) :
    (SmoothRep.pullback r.literalLeviHomeomorph A).representation.Equiv
      (dynamicInducing r A).representation :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ A) fun x => by
    have hx : conjugationEquiv (1 : rationalPoints G) (reverseLeviMembership r) x =
        r.literalLeviHomeomorph x := by
      apply Subtype.ext
      simp [conjugationEquiv_apply]
    ext v
    change A.representation (r.literalLeviHomeomorph x) v =
      A.representation (conjugationEquiv (1 : rationalPoints G) (reverseLeviMembership r) x) v
    rw [hx]

end Inducing

variable {Z : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  (a : ∀ p, (Z p).toGrp ⟶ (chosenLeviModel p).scheme)
  (ha : ∀ p, IsSplitComponent (a p))
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  (mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p)))
  [∀ p, (mu p).IsHaarMeasure]
  (d : ∀ p : SemistandardSpectralIndex i, CompactData p)
  (hG : IsConnectedReductive G)
  (rs : ∀ p : SemistandardSpectralIndex i, CocharacterPresentation hG p)

set_option hygiene false in
set_option quotPrecheck false in
local notation "Θ" => RationalSemistandardTheta.{u, uV} a ha mu

/-- The normalization of the dynamic presentation of the chosen representative
of an orbit: the split center and the quotient Haar measure are those of the
full index, transported along the literal identification of the Levi. -/
def baseNormalization (t : Θ) :
    LeviNormalization (rs t.1).hom (dynamicInducing (rs t.1) (base a ha mu t).obj) :=
  let L := (rs t.1).leviNormalization (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1)
    (base a ha mu t)
    (orbitRepresentative_isSquareIntegrable (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2)
  normalizationAt L (dynamicInducing (rs t.1) (base a ha mu t).obj)
    (isSquareIntegrableModCentralSubgroup_of_equiv L.center L.central
      (pullbackDynamicInducingEquiv (rs t.1) (base a ha mu t).obj) L.quotientMeasure
      L.squareIntegrable)
    (dynamicInducing_isIrreducible (rs t.1) (base a ha mu t))

/-- The base normalization has the split center and the quotient measure of
the full index. -/
theorem baseNormalization_matches (t : Θ) :
    WavePacketPairing.LeviNormalizationMatches hG a ha mu rs t
      (baseNormalization a ha mu hG rs t) :=
  (rs t.1).leviNormalization_matches (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1)
    (base a ha mu t)
    (orbitRepresentative_isSquareIntegrable (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2)

variable {K : OpenSubgroup (rationalPoints G)}

/-- The Weyl section comparison data at a common source compact: the given
cocharacter presentations, the base normalizations with the split centers and
quotient measures of the indices, and the closed section comparisons of the
actual normalized intertwining operators. -/
def WeylSectionComparisonData.atSourceCompact
    (hd : ∀ p, (d p).compact = K)
    (hcompact : WaldspurgerSourceNormalization.IsSourceCompactAt i K.toSubgroup)
    (hW : HasWeylRepresentatives i K.toSubgroup)
    (hmu : ∀ p, WavePacketPairing.SourceLeviQuotientHaar a mu (K := K) p) :
    WeylSectionComparisonData.{u, uV} a ha mu d hG where
  centralizer_le p := WavePacketPairing.sourceTorusCentralizer_le_levi (rs p)
  hasWeylRepresentatives p := (hd p).symm ▸ hW
  presentation := rs
  sameCompact p q := (hd q).trans (hd p).symm
  normalization := baseNormalization a ha mu hG rs
  sourceNormalization t :=
    WavePacketPairing.hasIntrinsicSourceNormalization_of_commonCompact hG a ha mu d rs t
      (baseNormalization a ha mu hG rs t) (hd t.1) hcompact (hmu t.1)
      (baseNormalization_matches a ha mu hG rs t)
  closedSectionComparison t q n :=
    WeylSections.closedSectionComparison (chosenLeviModel t.1) (chosenLeviModel q) (d t.1) (d q)
      (WavePacketPairing.sourceTorusCentralizer_le_levi (rs t.1)) n (base a ha mu t)
      (rs t.1) (rs q) ((hd q).trans (hd t.1).symm) (baseNormalization a ha mu hG rs t)

end Langlands.HarishChandraSchwartz.RationalSemistandard
