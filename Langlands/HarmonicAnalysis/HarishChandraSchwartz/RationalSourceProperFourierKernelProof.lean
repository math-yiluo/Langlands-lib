import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceProperFourierKernel
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCuspidalSemistandardComparisonProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardLeviFourierDataAt

/-! # The proper Fourier kernel at source normalization -/

noncomputable section

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.Aubert.General Langlands.BruhatTits.SpecialCompact
open Langlands.GroupScheme Langlands.Haar Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz

open RationalSemistandard RationalSemistandard.FourierInversion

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
  (μR : ∀ r, Measure (levi r ⧸ (chosenLeviModel r).splitCenter (a r)))
  [∀ r, (μR r).IsHaarMeasure] [∀ r, (μR r).IsInvInvariant]
  (d : ∀ r : SemistandardSpectralIndex i, CompactData r)

attribute [local instance] RationalSemistandardLeviFourierData.centerNormal
  RationalSemistandardLeviFourierData.quotientMeasurable
  RationalSemistandardLeviFourierData.quotientBorel
  RationalSemistandardLeviFourierData.quotientHaar_haar
  RationalSemistandardLeviFourierData.quotientHaar_inv
  RationalSemistandardLeviFourierData.ambientHaar_haar RationalSemistandardLeviFourierData.ambientHaar_right

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem leviFourier_injective_atSource
    [∀ r, BorelSpace (levi r ⧸ (chosenLeviModel r).splitCenter (a r))]
    (p : SemistandardSpectralIndex i)
    (b : RationalSemistandardLeviFourierData.{u, uV} (muG := RationalDynamicSource.ambientHaar K hK)
      hK hPK ρ a ha μR d p)
    (hρ : IsClosedSubgroup ρ)
    (hVertex : letI := b.model.reductive.isAffineHom
      WeakExpansion.IsSpecialVertexCompact b.nuM b.maximal b.compact)
    (hHaar : letI := b.model.reductive.isAffineHom
      letI : IsAffine b.model.scheme.X.left := isAffine_of_isAffineHom b.model.scheme.X.hom
      letI := b.model.reductive.smooth
      b.ambientHaar = RationalDynamicSource.ambientHaar b.compact b.compact_isCompact)
    (hdM : letI := b.model.reductive.isAffineHom
      ∀ q, (b.compactData q).compact = b.compact)
    (hμM : letI := b.model.reductive.isAffineHom
      letI := b.model.reductive.smooth
      ∀ q, b.quotientHaar q =
        (chosenLeviModel q).sourceQuotientHaar (b.splitCenterInclusion q) b.compact b.compact_isCompact)
    (hlt : letI := b.model.reductive.isAffineHom
      relativeRootRank b.iM < relativeRootRank i)
    (hLower : RationalStrictlyLowerRankSourceFourierInjectivityStatement.{u, uV} (relativeRootRank i)) :
    Function.Injective b.fourier := by
  rcases b with @⟨m, SM, iM, hiM, v, hv, KM, hKM, hI, μM, hMHaar, hMright, hweight,
    Ξ, σ, heΞ, heσ, μU, hUHaar, hUfinite, hdata, hE, hTrans, hmod,
    ZM, aM, haM, hnormal, hMeas, hBorel, μQ, hQHaar, hQinv, dM, hnormalize, hT, hcover⟩
  let : IsAffineHom m.scheme.X.hom := m.reductive.isAffineHom
  let : IsAffine m.scheme.X.left := isAffine_of_isAffineHom m.scheme.X.hom
  let := m.reductive.smooth
  change μM = RationalDynamicSource.ambientHaar KM hKM at hHaar
  subst μM
  have hρM := isClosedSubgroup_restrict_semistandardLevi ρ p m hρ
  have hLowerM := hLower F m.scheme m.reductive SM iM hiM hlt
  have hz := hLowerM m.reductive SM iM hiM v hv KM hKM hI hVertex N (ρ.restrict m.inclusion)
    hρM hweight ZM aM haM μQ dM hdM hμM hT
  dsimp (config := { instances := true }) only [RationalSemistandardLeviFourierData.fourier]
  have hinj := (fourierInjectivityStatement_iff m.reductive hiM hv hKM hI (ρ.restrict m.inclusion)
    hweight aM haM μQ dM (rationalSemistandardModularNormalization m.reductive hiM) hT).mp hz
  with_reducible_and_instances exact hinj

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Apply nested Fourier comparison and the smaller-rank zero case on
the actual Levi with its inherited vertex and source-normalized Haar. -/
theorem sourceProperFourierKernel
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) [∀ r, BorelSpace (levi r ⧸ (chosenLeviModel r).splitCenter (a r))]
    (hsw : SquareIntegrableWeight (RationalDynamicSource.ambientHaar K hK)
      (rationalXi hK hPK) (rationalHeight (F := F) ρ))
    (hT : ∀ (r : SemistandardSpectralIndex i)
      (A : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi r)),
      IsSquareIntegrableModCentralSubgroup ((chosenLeviModel r).splitCenter (a r))
        ((chosenLeviModel r).splitCenter_le_center (a r) (ha r)) A.obj.representation (μR r) →
        HasTemperedCoefficients (rationalXi hK hPK) (rationalHeight (F := F) ρ)
          ((normalizedInductionFunctor (decomposition r) (isClosed_radical r)).obj A.obj).representation) :
    SourceProperFourierKernelStatement hK hPK ρ a ha μR d hG hi hν hsw hT := by
  intro hρ hVertex hd hμ hLower
  let := sourceAmbientHaar_isMulRightInvariant hG hK
  intro f
  have hSpecial : SpecialCompactProperties F i ν K.toSubgroup := by
    obtain ⟨_, D, _, _, x, _, hS, he⟩ := hVertex
    exact he ▸ hS
  let trace (p : SemistandardSpectralIndex i) := semistandardLeviCompactTraceWithVertex hi ν hG hν K hVertex p
  let c (p : SemistandardSpectralIndex i) (_ : p.IsProper) :=
    RationalSemistandardLeviFourierData.ofSourceCompacts hK hPK ρ a ha μR d (trace p).val
      hG hi hν hSpecial hρ hd hμ
  refine rationalSemistandardProperFourier_eq_zero_iff_mem_cuspidal hG hi hν hsw
    (rationalSemistandardModularNormalization hG hi) hT
    rationalCuspidalSemistandardComparison hρ ?_ c ?_ f
  · intro t _
    let r := t.1
    let m := chosenLeviModel r
    let U := radical r
    let A := orbitRepresentative m (a r) (ha r) (μR r) t.2
    let μL := subgroupCompactOpenHaar K hK (levi r) (isClosed_levi_of_model m)
    let μU := subgroupCompactOpenHaar K hK U (isClosed_radical r)
    have hsq := orbitRepresentative_isSquareIntegrable m (a r) (ha r) (μR r) t.2
    obtain ⟨Ξ, hEval⟩ := fourierAnalyticAt hK hPK ρ m (d r) A _
      (m.splitCenter_le_center (a r) (ha r)) (μR r) hG hi hν hSpecial hρ (hd r) hsq
    exact ⟨μL, μU, Ξ, (fun m => rationalHeight (F := F) ρ (m : rationalPoints G)),
      subgroupCompactOpenHaar_isHaarMeasure _ _ _ _, hEval⟩
  · intro p hp hlt fM hfM
    have hz := leviFourier_injective_atSource hK hPK ρ a ha μR d p (c p hp) hρ (trace p).property
      rfl (fun _ => rfl) (fun _ => rfl) hlt hLower
    exact hz (hfM.trans ((c p hp).fourier.map_zero).symm)

end Langlands.HarishChandraSchwartz
