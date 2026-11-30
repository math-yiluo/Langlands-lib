import Langlands.Global.AdelicRestrictionSplitCentreCanonical
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalNestedFourierCoverageAtProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardFourierDetection
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardLeviSourceWeights
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardModularNormalizationProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardTemperedInductionAtProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardCompactAt
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalXiSquareIntegrableOfUpperBound

/-! # The Fourier data of the outer Levi at the source compact trace -/

noncomputable section

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.Aubert.General Langlands.BruhatTits.SpecialCompact
open Langlands.GroupScheme Langlands.Haar Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandardLeviFourierData

open RationalSemistandard

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {ν : cocharacterLattice S} {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  {Z : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  (a : ∀ r, (Z r).toGrp ⟶ (chosenLeviModel r).scheme) (ha : ∀ r, IsSplitComponent (a r))
  [∀ r, ((chosenLeviModel r).splitCenter (a r)).Normal]
  [∀ r, MeasurableSpace (levi r ⧸ (chosenLeviModel r).splitCenter (a r))]
  [∀ r, BorelSpace (levi r ⧸ (chosenLeviModel r).splitCenter (a r))]
  (μR : ∀ r, Measure (levi r ⧸ (chosenLeviModel r).splitCenter (a r)))
  [∀ r, (μR r).IsHaarMeasure] [∀ r, (μR r).IsInvInvariant]
  (d : ∀ r : SemistandardSpectralIndex i, CompactData r)
  {p : SemistandardSpectralIndex i}

local instance dataModelAffine (s : SemistandardLeviCompactTrace p K ν) :
    IsAffineHom s.model.scheme.X.hom := s.model.reductive.isAffineHom
local instance dataModelFiniteType (s : SemistandardLeviCompactTrace p K ν) :
    LocallyOfFiniteType s.model.scheme.X.hom := by
  let := s.model.reductive.smooth
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Construct the data for Fourier detection on the actual outer Levi at
the trace of the ambient compact, with the original restricted height. -/
def ofSourceCompacts (s : SemistandardLeviCompactTrace p K ν)
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) (hSpecial : SpecialCompactProperties F i ν K.toSubgroup)
    (hρ : IsClosedSubgroup ρ) (hd : ∀ r, (d r).compact = K)
    (hμ : ∀ r, μR r = (chosenLeviModel r).sourceQuotientHaar (a r) K hK) :
    RationalSemistandardLeviFourierData.{u, uV} (muG := RationalDynamicSource.ambientHaar K hK)
      hK hPK ρ a ha μR d p := by
  let m := s.model
  let iM := semistandardLeviSplitTorus p m.represents
  let KM := s.compact
  have hM : IsConnectedReductive m.scheme := m.reductive
  have hiM : IsMaximalSplitTorus iM :=
    isMaximalSplitTorus_semistandardLeviSplitTorus p m.represents m.closed hi
  have hρM := isClosedSubgroup_restrict_semistandardLevi ρ p m hρ
  let μM := RationalDynamicSource.ambientHaar KM s.isCompact
  letI : μM.IsHaarMeasure := inferInstanceAs (RationalDynamicSource.ambientHaar KM s.isCompact).IsHaarMeasure
  letI : μM.IsMulRightInvariant := Langlands.Haar.isMulRightInvariant_of_modularCharacter_eq_one
    (ambient_modularCharacter hM) μM
  have hweight : SquareIntegrableWeight μM (rationalXi s.isCompact s.iwasawa)
      (rationalHeight (F := F) (ρ.restrict m.inclusion)) := by
    obtain ⟨K0, hK0, _, _, hbasis, hcover, _⟩ := hasSpecialPacketCompact hiM ν hM s.generic
    exact rationalXiSquareIntegrable_of_upperBound rationalXiUpperBound F m.scheme hM
      S iM hiM ν s.generic K0.toSubgroup K0.isOpen hK0 hbasis hcover
      KM.toSubgroup KM.isOpen s.isCompact s.iwasawa N (ρ.restrict m.inclusion) hρM μM
  let μU := subgroupCompactOpenHaar K hK (radical p) (isClosed_radical p)
  let : LocallyCompactSpace (radical p) := (isClosed_radical p).locallyCompactSpace
  let : SecondCountableTopology (radical p) := TopologicalSpace.Subtype.secondCountableTopology _
  letI : μU.IsHaarMeasure := subgroupCompactOpenHaar_isHaarMeasure _ _ _ _
  letI : μU.Regular := subgroupCompactOpenHaar_regular _ _ _ _
  have hEstimate := m.constantTermEstimate_literalXi s.isCompact s.iwasawa hK hPK ρ μU
    hG hi hν s.generic hρ s.trace
  let centers (q : SemistandardSpectralIndex iM) :
      Σ T : CommGroupScheme (Spec (CommRingCat.of F)),
        {b : T.toGrp ⟶ (chosenLeviModel q).scheme // IsSplitComponent b} := by
    let L := (chosenLeviModel q).scheme
    let : IsAffineHom L.X.hom := (chosenLeviModel q).reductive.isAffineHom
    let : IsAffine L.X.left := isAffine_of_isAffineHom L.X.hom
    let : LocallyOfFiniteType L.X.hom := by
      let := (chosenLeviModel q).reductive.smooth
      infer_instance
    apply Classical.choice
    obtain ⟨T, b, hb⟩ := exists_isSplitComponent L
    exact ⟨T, b, hb⟩
  let b (q : SemistandardSpectralIndex iM) := (centers q).2.val
  have hb (q : SemistandardSpectralIndex iM) : IsSplitComponent (b q) := (centers q).2.property
  letI hN (q : SemistandardSpectralIndex iM) : ((chosenLeviModel q).splitCenter (b q)).Normal :=
    Subgroup.normal_of_le_center ((chosenLeviModel q).splitCenter_le_center (b q) (hb q))
  letI hMeas (q : SemistandardSpectralIndex iM) :
      MeasurableSpace (levi q ⧸ (chosenLeviModel q).splitCenter (b q)) := borel _
  letI hBorel (q : SemistandardSpectralIndex iM) :
      BorelSpace (levi q ⧸ (chosenLeviModel q).splitCenter (b q)) := ⟨rfl⟩
  let μQ (q : SemistandardSpectralIndex iM) := (chosenLeviModel q).sourceQuotientHaar (b q) KM s.isCompact
  letI hQHaar (q : SemistandardSpectralIndex iM) : (μQ q).IsHaarMeasure :=
    (chosenLeviModel q).sourceQuotientHaar_isHaar (b q) KM s.isCompact
  letI hQInv (q : SemistandardSpectralIndex iM) : (μQ q).IsInvInvariant :=
    (chosenLeviModel q).sourceQuotientHaar_isInvInvariant (b q) KM s.isCompact (hb q)
  let dM := CompactData.atMinimalIwasawa hM hiM s.generic s.isCompact s.iwasawa
  refine {
    model := m
    torus := S
    iM := iM
    maximal := hiM
    nuM := ν
    generic := s.generic
    compact := KM
    compact_isCompact := s.isCompact
    iwasawa := s.iwasawa
    ambientHaar := μM
    squareIntegrableWeight := hweight
    xi := m.literalXi s.isCompact s.iwasawa
    height := fun x => rationalHeight (F := F) ρ (x : rationalPoints G)
    xi_eq := fun x => (m.literalXi_pointHomeomorph s.isCompact s.iwasawa x).symm
    height_eq := rationalHeight_restrict_semistandardLevi ρ p m
    radicalHaar := μU
    constantTermData := constantTermData_restrictCharacter _ (isClosed_levi_of_model m) μU
    constantTermEstimate := hEstimate.1
    translations := hEstimate.2
    conjugationModulus := RationalSemistandardParabolicLift.sourceRadicalConjugation (p := p) K hK
    splitCenterTorus := fun q => (centers q).1
    splitCenterInclusion := b
    splitComponent := hb
    centerNormal := hN
    quotientMeasurable := hMeas
    quotientBorel := hBorel
    quotientHaar := μQ
    quotientHaar_haar := hQHaar
    quotientHaar_inv := hQInv
    compactData := dM
    normalization := rationalSemistandardModularNormalization hM hiM
    tempered := ?_
    coverage := ?_
  }
  · intro q A hsq
    exact temperedInductionAt s.isCompact s.iwasawa (ρ.restrict m.inclusion) A
      _ ((chosenLeviModel q).splitCenter_le_center (b q) (hb q)) (μQ q)
      hM hiM s.generic s.special hρM hsq
  · exact RationalSemistandardParabolicLift.sourceNestedFourierCoverage p m hK hPK s.isCompact
      s.iwasawa ρ a ha μR d b hb μQ dM hG hi hν s.generic hSpecial s.special hρ s.trace
      hd (fun _ => rfl) hμ (fun _ => rfl)

end Langlands.HarishChandraSchwartz.RationalSemistandardLeviFourierData
