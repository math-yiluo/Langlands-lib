import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceWavePacketFourier
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardSynthesisInverse
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceProperPacketIntegrabilityProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketConstantTermVanishingProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardFourierAnalyticAtProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardFourierRegularityProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardFourierThetaSupport
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardCuspidalFourierVanishing

/-! # Waldspurger VII.2.3 at the source compact

Corollaire VII.2.3 of Waldspurger (2003) for the actual semistandard wave packets at the
source compact `K`: the Fourier family of the packet of a smooth section on an orbit of a
semistandard Levi `M` vanishes at every full index whose Levi is not conjugate to `M`.
`rationalSourceComponentVanishing` proves `RationalSourceComponentVanishingStatement`.
`componentVanishing_of_constantTermVanishing` derives it from Proposition VI.4.1(i),
`NonconjugateConstantTermVanishingStatement`, by a case split on the relative ranks. The
other declarations supply Lemme VI.2.2 (the integrability in formula (1) of the proof of
VII.2.2), the smoothness of the Fourier components and Lemme VII.1.2 at one index. -/

noncomputable section

set_option maxRecDepth 4096

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ComplexConjugate
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.Haar

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- Rational conjugacy of the literal Levi subgroups is symmetric. -/
theorem levisConjugate_symm {p p' : SemistandardSpectralIndex i} (h : LevisConjugate p p') :
    LevisConjugate p' p := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g⁻¹, ?_⟩
  rw [← hg, Subgroup.map_map]
  conv_rhs => rw [← Subgroup.map_id (levi p)]
  congr 1
  ext x
  simp [mul_assoc]

variable (hG : IsConnectedReductive G)
  {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  [∀ p, IsAffine (T p).X.left]
  (a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme)
  (ha : ∀ p, IsSplitComponent (a p))
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, (rationalPoints.map (a p)).range.Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  (mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p)))
  [∀ p, (mu p).IsHaarMeasure] [∀ p, (mu p).IsInvInvariant]
  (d : ∀ p : SemistandardSpectralIndex i, CompactData p)
  (rs : ∀ p : SemistandardSpectralIndex i, CocharacterPresentation hG p)
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ theta : RationalSemistandardTheta.{u, uV} a ha mu, OrbitPacketData (rs theta.1)
    (orbitRepresentative (chosenLeviModel theta.1) (a theta.1) (ha theta.1) (mu theta.1) theta.2))
  {nu : cocharacterLattice S} {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i nu ∅) (K : Subgroup (rationalPoints G)))
  {N : ℕ} [Nonempty (Fin N)] (rho : MatrixRepresentation G (Fin N))
  (hi : IsMaximalSplitTorus i) (hnu : IsGenericCocharacter i nu)
  (hsw : SquareIntegrableWeight (RationalDynamicSource.ambientHaar K hK)
    (rationalXi hK hPK) (rationalHeight (F := F) rho))
  (hdelta : ∀ p : SemistandardSpectralIndex i, ModularNormalization p)
  (hT : ∀ (p : SemistandardSpectralIndex i)
    (A : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p)),
    IsSquareIntegrableModCentralSubgroup ((chosenLeviModel p).splitCenter (a p))
      ((chosenLeviModel p).splitCenter_le_center (a p) (ha p)) A.obj.representation (mu p) →
    HasTemperedCoefficients (rationalXi hK hPK) (rationalHeight (F := F) rho)
      ((normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj A.obj).representation)

local instance componentVanishingParabolicLC (p : SemistandardSpectralIndex i) :
    LocallyCompactSpace (parabolic p) := (isClosed_parabolic p).locallyCompactSpace

local instance componentVanishingCompactOpen :
    Nonempty (CompactOpenSubgroup (rationalPoints G)) :=
  ⟨Langlands.BruhatTits.rationalPointCompactOpenSubgroup F G⟩

omit [∀ p, (mu p).IsInvInvariant] in
include hsw hi hnu in
set_option maxHeartbeats 2000000 in
/-- Lemma VI.2.2 gives the integrability used in formula (1) of the proof of VII.2.2, at
every full index whose compact picture uses the compact of the Schwartz space. -/
theorem orbitProductIntegrability_of_compact_eq
    (theta : RationalSemistandardTheta.{u, uV} a ha mu) (hd : (d theta.1).compact = K) :
    OrbitProductIntegrabilityStatement hG a ha mu d rs hindex Q hK hPK rho theta := by
  intro v f
  have hw := rationalL2Weights K.isOpen hK hPK rho hsw
  have hΞc : Continuous fun h => ((rationalXi hK hPK h : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_rationalXi K.isOpen hK hPK)
  have hgrowth : HasTemperedGrowth (rationalXi hK hPK) (rationalHeight (F := F) rho)
      fun h => ((rationalXi hK hPK h : ℝ) : ℂ) := by
    refine ⟨1, 0, fun h => ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (rationalXi_pos K.isOpen hK hPK h).le,
      Real.rpow_zero, one_mul, mul_one]
  obtain ⟨s, hs⟩ := (hasTemperedGrowth_iff (rationalXi_pos K.isOpen hK hPK)
    (rationalHeight_nonneg rho) _).mp hgrowth
  have hint : Integrable (fun h => f h * ((rationalXi hK hPK h : ℝ) : ℂ))
      (RationalDynamicSource.ambientHaar K hK) :=
    Space.integrable_mul hw hΞc (r := -s) (by rwa [neg_neg]) f
  obtain ⟨c, -, hc⟩ := exists_norm_sourceCoefficient_le_rationalXi hG hi hnu hK hPK
    (chosenLeviModel theta.1) (rs theta.1) (d theta.1) hd
    (orbitRepresentative (chosenLeviModel theta.1) (a theta.1) (ha theta.1) (mu theta.1) theta.2)
    ((chosenLeviModel theta.1).splitCenter (a theta.1))
    ((chosenLeviModel theta.1).splitCenter_le_center (a theta.1) (ha theta.1)) (mu theta.1)
    (orbitRepresentative_isSquareIntegrable (chosenLeviModel theta.1) (a theta.1) (ha theta.1)
      (mu theta.1) theta.2)
    v
  have := SourcePacket.sourceOrbit_compactSpace (chosenLeviModel theta.1) (a theta.1)
    (ha theta.1) (mu theta.1)
    (orbitRepresentative (chosenLeviModel theta.1) (a theta.1) (ha theta.1) (mu theta.1) theta.2)
    (orbitRepresentative_isSquareIntegrable (chosenLeviModel theta.1) (a theta.1) (ha theta.1)
      (mu theta.1) theta.2)
  have hD : Continuous (GlobalForm.componentDensity hG a ha mu rs Q theta) :=
    SourceForm.continuous_orbitDensity hG (chosenLeviModel theta.1) (rs theta.1)
      (orbitRepresentative (chosenLeviModel theta.1) (a theta.1) (ha theta.1) (mu theta.1) theta.2)
      ((chosenLeviModel theta.1).splitCenter (a theta.1))
      ((chosenLeviModel theta.1).splitCenter_le_center (a theta.1) (ha theta.1)) (mu theta.1)
      (orbitRepresentative_isSquareIntegrable (chosenLeviModel theta.1) (a theta.1) (ha theta.1)
        (mu theta.1) theta.2) (Q theta)
  have hEO (h : rationalPoints G) :=
    SourcePacket.continuous_coefficient hG (chosenLeviModel theta.1) (rs theta.1) (d theta.1)
      (orbitRepresentative (chosenLeviModel theta.1) (a theta.1) (ha theta.1) (mu theta.1) theta.2)
      ((chosenLeviModel theta.1).splitCenter (a theta.1))
      ((chosenLeviModel theta.1).splitCenter_le_center (a theta.1) (ha theta.1)) (mu theta.1)
      (orbitRepresentative_isSquareIntegrable (chosenLeviModel theta.1) (a theta.1) (ha theta.1)
        (mu theta.1) theta.2) v h
  have hΞ (h : rationalPoints G) : 0 ≤ rationalXi hK hPK h :=
    (rationalXi_pos K.isOpen hK hPK h).le
  have hprod := integrable_prod_mul_of_le_weight (RationalDynamicSource.ambientHaar K hK)
    (SourceMeasure.normalizedOrbitMeasure (chosenLeviModel theta.1) (a theta.1) (ha theta.1)
      (hindex theta.1) (mu theta.1) (discreteSeriesClass ((chosenLeviModel theta.1).splitCenter
        (a theta.1)) ((chosenLeviModel theta.1).splitCenter_le_center (a theta.1) (ha theta.1))
        (mu theta.1)
        (orbitRepresentative (chosenLeviModel theta.1) (a theta.1) (ha theta.1) (mu theta.1)
          theta.2)
        (orbitRepresentative_isSquareIntegrable (chosenLeviModel theta.1) (a theta.1)
          (ha theta.1) (mu theta.1) theta.2)))
    (Space.continuous f) hΞ hint (Complex.continuous_conj.comp hD)
    (fun ω => Complex.continuous_conj.comp (LocallyConstant.continuous _))
    (fun h => Complex.continuous_conj.comp (hEO h))
    (fun ω h => (Complex.norm_conj _).trans_le (hc ω h))
  refine hprod.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply, map_mul]
  ring

set_option hygiene false in
local notation "Fourier" => (
  letI := SynthesisInverse.sourceHaar_isMulRightInvariant hG hK
  rationalSemistandardFourierFamily hG hi hnu hK hPK rho hsw a ha mu d hdelta hT)

omit [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal] in
include hsw hi hnu in
/-- The analytic inputs of Lemme VII.1.2 at an index whose compact picture uses the
compact of the Schwartz space give smoothness of the Fourier component there. -/
theorem fourierFamily_mem_componentSpace_of_compact_eq (hrho : IsClosedSubgroup rho)
    (hspecial : BruhatTits.SpecialCompact.SpecialCompactProperties F i nu
      (K : Subgroup (rationalPoints G)))
    (theta : RationalSemistandardTheta.{u, uV} a ha mu) (hd : (d theta.1).compact = K)
    (f : RationalSchwartzSpace hK hPK rho) :
    Fourier f theta ∈ rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d theta := by
  let := SynthesisInverse.sourceHaar_isMulRightInvariant hG hK
  obtain ⟨XiM, hin⟩ := fourierAnalyticAt hK hPK rho (chosenLeviModel theta.1) (d theta.1)
    (orbitRepresentative (chosenLeviModel theta.1) (a theta.1) (ha theta.1) (mu theta.1) theta.2)
    ((chosenLeviModel theta.1).splitCenter (a theta.1))
    ((chosenLeviModel theta.1).splitCenter_le_center (a theta.1) (ha theta.1)) (mu theta.1)
    hG hi hnu hspecial hrho hd
    (orbitRepresentative_isSquareIntegrable (chosenLeviModel theta.1) (a theta.1) (ha theta.1)
      (mu theta.1) theta.2)
  exact rationalSemistandardFourierFamilySmoothness hG hi hnu hK hPK rho hsw a ha mu d hdelta hT
    theta _ _ XiM _ hin f

omit [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal] in
include hsw hi hnu in
/-- Lemme VII.1.2 at one full index: if the normalized constant term of a Schwartz
function along the radical of the index vanishes at every pair of translates, for the
compact-normalized radical Haar measure, the Fourier component of the function there
vanishes. -/
theorem fourierFamily_eq_zero_of_constantTermInd_eq_zero (hrho : IsClosedSubgroup rho)
    (hspecial : BruhatTits.SpecialCompact.SpecialCompactProperties F i nu
      (K : Subgroup (rationalPoints G)))
    (theta : RationalSemistandardTheta.{u, uV} a ha mu) (hd : (d theta.1).compact = K)
    (f : RationalSchwartzSpace hK hPK rho)
    (hf : ∀ g : rationalPoints G × rationalPoints G,
      constantTermInd (subgroupCompactOpenHaar K hK (radical theta.1) (isClosed_radical theta.1))
        (semistandardUnipotentModulus theta.1) f g = 0) :
    Fourier f theta = 0 := by
  let := SynthesisInverse.sourceHaar_isMulRightInvariant hG hK
  obtain ⟨XiM, hin⟩ := fourierAnalyticAt hK hPK rho (chosenLeviModel theta.1) (d theta.1)
    (orbitRepresentative (chosenLeviModel theta.1) (a theta.1) (ha theta.1) (mu theta.1) theta.2)
    ((chosenLeviModel theta.1).splitCenter (a theta.1))
    ((chosenLeviModel theta.1).splitCenter_le_center (a theta.1) (ha theta.1)) (mu theta.1)
    hG hi hnu hspecial hrho hd
    (orbitRepresentative_isSquareIntegrable (chosenLeviModel theta.1) (a theta.1) (ha theta.1)
      (mu theta.1) theta.2)
  let := hin.ambient_inv
  let := hin.ambient_sigmaFinite
  let := hin.levi_left
  let := hin.levi_right
  let := hin.levi_inv
  let := hin.levi_sfinite
  let := hin.radical_left
  let := hin.radical_right
  let := hin.radical_sfinite
  let : Nonempty (CompactOpenSubgroup (levi theta.1)) := by
    obtain ⟨L, hLc, _⟩ := compactOpenCofinal theta.1 (d theta.1) ⊤
    exact ⟨⟨L, hLc⟩⟩
  funext A
  rw [rationalSemistandardFourierFamily_apply,
    rationalSemistandardInducedFourierTransform_eq_inducedFourierTransform]
  refine inducedFourierTransform_eq_zero_of_constantTermInd_eq_zero
    (decomposition theta.1) (isClosed_radical theta.1) (isClosed_parabolic theta.1)
    (d theta.1).projection_continuous (d theta.1).compact (d theta.1).isCompact
    (d theta.1).factorization_mem
    _ (hdelta theta.1) A.val.obj (compactOpenCofinal theta.1 (d theta.1))
    ((chosenLeviModel theta.1).splitCenter (a theta.1))
    ((chosenLeviModel theta.1).splitCenter_le_center (a theta.1) (ha theta.1)) (mu theta.1) _
    A.val.property.1
    (rationalL2Weights K.isOpen hK hPK rho hsw) _ (rationalXi_inv hG hi hnu K.isOpen hK hPK)
    (rationalHeight_inv rho) hin.radical_unimodular hin.levi_weights (hin.orbit_tempered A)
    hin.levi_xi_inv hin.levi_height_inv hin.constant_term hin.conjugation_modulus
    hin.constant_term_estimate (rationalTranslationWeights K.isOpen hK hPK rho)
    hin.levi_translations hin.ambient_compact_volume hin.compact_factorization
    hin.levi_compact_volume hin.radical_compact_volume f (hin.double_integrability f A) ?_
  intro g
  apply Subtype.ext
  exact hf g

omit [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  [∀ p, (mu p).IsHaarMeasure] [∀ p, (mu p).IsInvInvariant] in
/-- The quotient Haar measures `sourceQuotientHaar` normalized by `K` satisfy the
normalization `SourceLeviQuotientHaar` of Proposition VI.4.1. -/
theorem sourceLeviQuotientHaar_of_eq
    (hmu : ∀ p, mu p = (chosenLeviModel p).sourceQuotientHaar (a p) K hK)
    (p : SemistandardSpectralIndex i) : SourceLeviQuotientHaar a mu (K := K) p := by
  rw [SourceLeviQuotientHaar, hmu p]
  exact (chosenLeviModel p).sourceQuotientHaar_normalized (a p) K hK

local instance componentVanishingLeviAffine (p : SemistandardSpectralIndex i) :
    IsAffineHom (chosenLeviModel p).scheme.X.hom := (chosenLeviModel p).reductive.isAffineHom

set_option hygiene false in
local notation "rankLevi" p:max =>
  relativeRootRank (semistandardLeviSplitTorus p (chosenLeviModel p).represents)

include hsw hi hnu in
set_option maxHeartbeats 2000000 in
/-- Corollaire VII.2.3 from Proposition VI.4.1(i). For a target Levi of at most the
source rank, VI.4.1(i) and Lemme VII.1.2 give the vanishing directly. For a target of
larger rank, the component is detected by pairings with the packets at the target
index. By conjugate symmetry and formula (1) of the proof of VII.2.2, each pairing is
the conjugate of the scalar component form evaluated at the source Fourier component
of the target packet. That component vanishes by the first case with the roles exchanged. -/
theorem componentVanishing_of_constantTermVanishing (hrho : IsClosedSubgroup rho)
    (hvertex : WeakExpansion.IsSpecialVertexCompact nu hi K)
    (hhaar : ∀ p, SourceLeviQuotientHaar a mu (K := K) p)
    (hn : GlobalForm.DensityNonnegative hG a ha mu rs Q)
    (hdense : GlobalForm.DensityPositiveDense hG a ha mu rs Q)
    (hmem : ComponentSchwartzMembershipStatement hG a ha mu d rs hindex Q hK hPK rho)
    (hvan : NonconjugateConstantTermVanishingStatement hK hPK rho hG hi a ha mu d rs hindex Q) :
    ComponentVanishingStatement hG a ha mu d rs hindex Q hK hPK rho hi hnu hsw hdelta hT hmem := by
  intro hsource theta v theta' hnon
  have hlow : ∀ (t t' : RationalSemistandardTheta.{u, uV} a ha mu)
      (w : rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d t),
      rankLevi t'.1 ≤ rankLevi t.1 → ¬ LevisConjugate t.1 t'.1 →
        Fourier (schwartzPacket hG a ha mu d rs hindex Q hK hPK rho hmem t w) t' = 0 :=
    fun t t' w hrank hnc =>
      fourierFamily_eq_zero_of_constantTermInd_eq_zero hG a ha mu d hK hPK rho hi hnu hsw hdelta
        hT hrho hsource.1 t' (hsource.2.1 t'.1) _
        (fun g => (hvan hnu hrho hvertex hsource hhaar hmem t w t'.1 hrank hnc g).2)
  rcases le_total (rankLevi theta'.1) (rankLevi theta.1) with hrank | hrank
  · exact hlow theta theta' v hrank hnon
  have hsm := fourierFamily_mem_componentSpace_of_compact_eq hG a ha mu d hK hPK rho hi hnu hsw
    hdelta hT hrho hsource.1
  apply (component_eq_zero_iff_forall_pairing_eq_zero hG a ha mu d rs hindex Q hK hPK rho
    hi hnu hsw hdelta hT theta' hn hdense
    (orbitProductIntegrability_of_compact_eq hG a ha mu d rs hindex Q hK hPK rho hi hnu hsw
      theta' (hsource.2.1 theta'.1))
    _ (hsm theta' (hsource.2.1 theta'.1) _)).mpr
  intro v'
  let f' := schwartzPacket hG a ha mu d rs hindex Q hK hPK rho hmem theta' v'
  have hzero : Fourier f' theta = 0 :=
    hlow theta' theta v' hrank (fun h => hnon (levisConjugate_symm h))
  have hform := packet_pairing_eq_componentForm hG a ha mu d rs hindex Q hK hPK rho hi hnu hsw
    hdelta hT theta hn
    (orbitProductIntegrability_of_compact_eq hG a ha mu d rs hindex Q hK hPK rho hi hnu hsw
      theta (hsource.2.1 theta.1))
    v f' (hsm theta (hsource.2.1 theta.1) f')
  have hw : (⟨Fourier f' theta, hsm theta (hsource.2.1 theta.1) f'⟩ :
      rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d theta) = 0 := Subtype.ext hzero
  rw [hw, map_zero] at hform
  rw [pairing_conj_symm]
  change conj (HarishChandraSchwartz.pairing (RationalDynamicSource.ambientHaar K hK)
    (GlobalSynthesis.componentPacket hG a ha mu d rs hindex Q theta v) f') = 0
  rw [hform, map_zero]

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

namespace Langlands.HarishChandraSchwartz

open RationalSemistandard RationalSemistandard.WavePacketPairing

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

/-- **Waldspurger, Corollaire VII.2.3, at the source compact.** The Fourier family of the
actual wave packet of a smooth section on an orbit of a semistandard Levi `M` vanishes at
every full index whose Levi is not conjugate to `M`. Proposition VI.4.1(i) is
`nonconjugateConstantTermVanishing`. -/
theorem rationalSourceComponentVanishing : RationalSourceComponentVanishingStatement.{u, uV} := by
  intro F _ _ _ _ G _ _ hG S i hi ν hν K hK hPK hvertex _ N _ ρ hρ T _ a ha _ _ _ _ mu _ _ d _
    hmu hindex rs Q _ hn hdense hmem hsw hdelta hT
  exact componentVanishing_of_constantTermVanishing
    hG a ha mu d rs hindex Q hK hPK ρ hi hν hsw hdelta hT hρ hvertex
    (sourceLeviQuotientHaar_of_eq a mu hK hmu)
    hn hdense hmem (nonconjugateConstantTermVanishing hK hPK ρ hG hi a ha mu d rs hindex Q)

end Langlands.HarishChandraSchwartz
