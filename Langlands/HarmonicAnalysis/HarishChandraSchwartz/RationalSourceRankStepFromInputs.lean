import Langlands.Global.AdelicRestrictionSplitCentreCanonical
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceRankInduction
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceProjectedLevels
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceSynthesisInputsBridge
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardComparisonDataAt
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardPacketsAt
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardCompactAt
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardTemperedInductionAtProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalXiSquareIntegrableOfUpperBound
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalXiUpperBoundProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSpecialPacketCompact
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardFourierFiberTransportProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardFourierCharacterSymmetryProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalOrbitCentralFiberAdapter
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalLeviDynamicIwasawa

/-! # The positive-rank projected-level step from the source wave-packet inputs -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ComplexConjugate
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz

open RationalSemistandard RationalSemistandard.FourierInversion

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

section Step

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] in
/-- An Iwasawa pair gives both orders of the point product. -/
theorem pointProductEqualities_of_isIwasawaPair {P K : Subgroup (rationalPoints G)}
    (h : IsIwasawaPair P K) : BruhatTits.Iwasawa.PointProductEqualities P K := by
  constructor
  · symm
    rw [Set.eq_univ_iff_forall]
    intro g
    obtain ⟨p, hp, k, hk, rfl⟩ := h g
    exact Set.mul_mem_mul hp hk
  · symm
    rw [Set.eq_univ_iff_forall]
    intro g
    obtain ⟨p, hp, k, hk, hg⟩ := h g⁻¹
    have : g = k⁻¹ * p⁻¹ := by rw [← mul_inv_rev, ← hg, inv_inv]
    rw [this]
    exact Set.mul_mem_mul (K.inv_mem hk) (P.inv_mem hp)

variable {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  (a : ∀ t, (T t).toGrp ⟶ (chosenLeviModel t).scheme)
  (ha : ∀ t, IsSplitComponent (a t))
  [∀ t, ((chosenLeviModel t).splitCenter (a t)).Normal]
  [∀ t, IsAffine (T t).X.left] [∀ t, (rationalPoints.map (a t)).range.Normal]
  (hG : IsConnectedReductive G)
  {nu : cocharacterLattice S}
  (hi : IsMaximalSplitTorus i) (hnu : IsGenericCocharacter i nu)
  {K : OpenSubgroup (rationalPoints G)} (hKc : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i nu ∅) (K : Subgroup (rationalPoints G)))
  {N : ℕ} [Nonempty (Fin N)] (rho : MatrixRepresentation G (Fin N))

set_option maxHeartbeats 16000000 in
include a ha hG hnu in
/-- With chosen split components of the Levi models, the four source
wave-packet inputs give a degree-zero operator on the Schwartz space at the
source compact and Haar measure, the strictly lower ranks being known. -/
theorem rationalSourceDegreeZeroOperator_of_inputs
    (h : RationalSourceSynthesisInputsStatement.{u, uV})
    (hrho : IsClosedSubgroup rho) (hvertex : WeakExpansion.IsSpecialVertexCompact nu hi K)
    (hKρ : K.toSubgroup ≤ rationalHeightSubgroup (F := F) rho)
    (hlow : RationalStrictlyLowerRankOrbitFinitenessStatement.{u, uV} (relativeRootRank i))
    (hlower : RationalStrictlyLowerRankSourceFourierInjectivityStatement.{u, uV}
      (relativeRootRank i)) :
    ∃ P : RationalSchwartzSpace hKc hPK rho →ₗ[ℂ] RationalSchwartzSpace hKc hPK rho,
      IsRationalDegreeZeroOperator hKc hPK rho (RationalDynamicSource.ambientHaar K hKc) P := by
  have ⟨hspecial, hcompact⟩ :
      BruhatTits.SpecialCompact.SpecialCompactProperties F i nu K.toSubgroup ∧
        WaldspurgerSourceNormalization.IsSourceCompactAt i K.toSubgroup := by
    let : Mono i.hom.hom.left := hi.isSplitSubtorus.mono
    obtain ⟨Z, D, hA, _, x, hx, hprops, hKx⟩ := hvertex
    have hspecial : BruhatTits.SpecialCompact.SpecialCompactProperties F i nu K.toSubgroup :=
      hKx ▸ hprops
    exact ⟨hspecial, ⟨hspecial.2.1, hi, Z, D, x, hA.omegaCompatible, hx, hKx⟩⟩
  let hMeas (p : SemistandardSpectralIndex i) :
      MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p)) := borel _
  let hBorel (p : SemistandardSpectralIndex i) :
      BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p)) := ⟨rfl⟩
  let mu (p : SemistandardSpectralIndex i) := (chosenLeviModel p).sourceQuotientHaar (a p) K hKc
  let hHaar (p : SemistandardSpectralIndex i) : (mu p).IsHaarMeasure :=
    (chosenLeviModel p).sourceQuotientHaar_isHaar (a p) K hKc
  let hInv (p : SemistandardSpectralIndex i) : (mu p).IsInvInvariant :=
    (chosenLeviModel p).sourceQuotientHaar_isInvInvariant (a p) K hKc (ha p)
  let d := CompactData.atMinimalIwasawa hG hi hnu hKc hPK
  let rs (p : SemistandardSpectralIndex i) :=
    CocharacterPresentation.ofCoverage hG semistandardSpectralDynamicCoverage hi p
  have hhaar (p : SemistandardSpectralIndex i) :
      WavePacketPairing.SourceLeviQuotientHaar a mu (K := K) p :=
    (chosenLeviModel p).sourceQuotientHaar_normalized (a p) K hKc
  let C : WeylSectionComparisonData.{u, uV} a ha mu d hG :=
    WeylSectionComparisonData.atSourceCompact a ha mu d hG rs (fun _ => rfl) hcompact
      hspecial.2.2.1 hhaar
  have products : BruhatTits.Iwasawa.DynamicParabolicProducts K.toSubgroup := fun χ =>
    pointProductEqualities_of_isIwasawaPair
      (isIwasawaPair_dynamicParabolic_of_minimal hG hi hnu hPK χ)
  let Q := packetsAtCompact hG a ha mu rs K hKc products
  let := sourceAmbientHaar_isMulRightInvariant hG hKc
  have hsw : SquareIntegrableWeight (RationalDynamicSource.ambientHaar K hKc)
      (rationalXi hKc hPK) (rationalHeight (F := F) rho) := by
    obtain ⟨K0, hK0, _, _, hbasis, hcover, _⟩ := hasSpecialPacketCompact hi nu hG hnu
    exact rationalXiSquareIntegrable_of_upperBound rationalXiUpperBound F G hG
      S i hi nu hnu K0.toSubgroup K0.isOpen hK0 hbasis hcover
      K.toSubgroup K.isOpen hKc hPK N rho hrho (RationalDynamicSource.ambientHaar K hKc)
  have hT : ∀ (p : SemistandardSpectralIndex i)
      (A : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p)),
      IsSquareIntegrableModCentralSubgroup ((chosenLeviModel p).splitCenter (a p))
        ((chosenLeviModel p).splitCenter_le_center (a p) (ha p)) A.obj.representation (mu p) →
      HasTemperedCoefficients (rationalXi hKc hPK) (rationalHeight (F := F) rho)
        ((normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj
          A.obj).representation := fun p A hsq =>
    temperedInductionAt hKc hPK rho A _
      ((chosenLeviModel p).splitCenter_le_center (a p) (ha p)) (mu p)
      hG hi hnu hspecial hrho hsq
  have hindex (p : SemistandardSpectralIndex i) :
      (RenardCartan.splitValuationImage (a p)).FiniteIndex :=
    finiteIndex_splitValuationImage_of_isSplitComponent (chosenLeviModel p).reductive
      (a p) (ha p)
  obtain ⟨hinv, horbit, hcont, hvanish⟩ :=
    rationalSourceSynthesisHypotheses a ha mu d hG C hi hnu hKc hPK rho hsw hT hindex Q
      (fun _ => rfl) (fun _ => rfl) h hrho hvertex (fun _ => rfl)
  have hmem := GlobalSynthesis.schwartzMembership_of_componentContinuity hG a ha mu d C.presentation
    hindex Q K hKc hKc hPK rho hcont
  have hinvG : (RationalDynamicSource.ambientHaar K hKc).IsInvInvariant :=
    isInvInvariant_of_squareIntegrableWeight hG hKc hPK rho hsw
  have hcovariance : RationalSemistandardFourierCovarianceStatement hi hnu hKc hPK rho hsw
      a ha mu d (rationalSemistandardModularNormalization hG hi) hT C :=
    rationalSemistandardFourierCovariance_of_fiberTransport hi hnu hKc hPK rho hsw a ha mu d
      (rationalSemistandardModularNormalization hG hi) hT C
      (rationalSemistandardFourierFiberTransport a ha mu d _ C)
  exact rationalSourceDegreeZeroOperator_of_synthesis a ha mu d hG C hi hnu hKc hPK rho
    hsw hT hlow hindex Q hmem (fun _ => rfl) (fun _ => rfl) hrho hvertex (fun _ => rfl)
    hlower hinv hcovariance
    (semistandardInducedCharacterSymmetry hG hi hnu hKc hPK rho a ha mu d hsw hT)
    horbit hcont hvanish hKρ

end Step

set_option maxHeartbeats 2000000 in
/-- The four source wave-packet inputs give a degree-zero operator at every
special-vertex compact and adapted closed height of a group whose strictly
lower ranks are known. -/
theorem rationalSourceDegreeZeroOperator_of_synthesisInputs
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
    (hKρ : K.toSubgroup ≤ rationalHeightSubgroup (F := F) ρ)
    (hlow : RationalStrictlyLowerRankOrbitFinitenessStatement.{u, uV} (relativeRootRank i))
    (hlower : RationalStrictlyLowerRankSourceFourierInjectivityStatement.{u, uV}
      (relativeRootRank i)) :
    ∃ P : RationalSchwartzSpace hK hPK ρ →ₗ[ℂ] RationalSchwartzSpace hK hPK ρ,
      IsRationalDegreeZeroOperator hK hPK ρ (RationalDynamicSource.ambientHaar K hK) P := by
  let centers (p : SemistandardSpectralIndex i) :
      Σ T : CommGroupScheme (Spec (CommRingCat.of F)),
        {b : T.toGrp ⟶ (chosenLeviModel p).scheme // IsSplitComponent b} := by
    let L := (chosenLeviModel p).scheme
    let : IsAffineHom L.X.hom := (chosenLeviModel p).reductive.isAffineHom
    let : IsAffine L.X.left := isAffine_of_isAffineHom L.X.hom
    let : LocallyOfFiniteType L.X.hom := by
      let := (chosenLeviModel p).reductive.smooth
      infer_instance
    apply Classical.choice
    obtain ⟨T, b, hb⟩ := exists_isSplitComponent L
    exact ⟨⟨T, b, hb⟩⟩
  let a (p : SemistandardSpectralIndex i) := (centers p).2.val
  have ha (p : SemistandardSpectralIndex i) : IsSplitComponent (a p) := (centers p).2.property
  let hN (p : SemistandardSpectralIndex i) : ((chosenLeviModel p).splitCenter (a p)).Normal :=
    Subgroup.normal_of_le_center ((chosenLeviModel p).splitCenter_le_center (a p) (ha p))
  let hAff (p : SemistandardSpectralIndex i) : IsAffine (centers p).1.X.left := by
    let := (ha p).1.1.1.isAffineHom
    exact isAffine_of_isAffineHom (centers p).1.toGrp.X.hom
  let hR (p : SemistandardSpectralIndex i) : (rationalPoints.map (a p)).range.Normal :=
    Subgroup.normal_of_le_center (ha p).isCentralSplitTorus.isCentral.range_le_center
  exact rationalSourceDegreeZeroOperator_of_inputs a ha hG hi hν hK hPK ρ h hρ hvertex hKρ
    hlow hlower

/-- The four source wave-packet inputs give the positive-rank
projected-level step of the rank induction. -/
theorem rationalSourceProjectedLevelRankStep_of_synthesisInputs
    (h : RationalSourceSynthesisInputsStatement.{u, uV}) :
    RationalSourceProjectedLevelRankStepStatement.{u, uV} := by
  intro F _ _ _ _ G _ _ hG S i hi ν hν _ K hK hPK hvertex N _ ρ hρ hKρ hlow hlower
  obtain ⟨P, hP⟩ := rationalSourceDegreeZeroOperator_of_synthesisInputs h hG hi hν hK hPK
    hvertex ρ hρ hKρ hlow hlower
  exact rationalCuspidalProjectedLevelsFiniteAt_of_degreeZeroOperator hG hi hν hK hPK ρ hρ hP

end Langlands.HarishChandraSchwartz
