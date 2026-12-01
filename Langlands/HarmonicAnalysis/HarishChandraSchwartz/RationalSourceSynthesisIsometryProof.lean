import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceSynthesisIsometry
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketDetection
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceProperPacketIntegrabilityProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardDensitySignProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardTemperedInductionAtProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardModularNormalizationProof

/-! # Proof that the inverse identity gives the isometry at the source compact -/

noncomputable section

set_option maxRecDepth 4096

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ComplexConjugate
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz

open RationalSemistandard

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

section Pairing

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}
  (hG : IsConnectedReductive G)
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

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
omit [∀ p, (mu p).IsInvInvariant] in
/-- Lemma VI.2.2 on every full component: when the compact pictures use `K`, the
product of a Schwartz function with the conjugate of the density-weighted
coefficient of a smooth orbit section is integrable on the product of the group,
with the Haar measure normalized by `K`, and the orbit. -/
theorem orbitProductIntegrability_of_compact (hi : IsMaximalSplitTorus i)
    (hnu : IsGenericCocharacter i nu) (hrho : IsClosedSubgroup rho)
    (hd : ∀ p, (d p).compact = K) (theta : RationalSemistandardTheta.{u, uV} a ha mu) :
    WavePacketPairing.OrbitProductIntegrabilityStatement hG a ha mu d rs hindex Q hK hPK rho
      theta := by
  intro v f
  have : Nonempty (CompactOpenSubgroup (rationalPoints G)) :=
    ⟨Langlands.BruhatTits.rationalPointCompactOpenSubgroup F G⟩
  obtain ⟨L, hLc, -, -, hbasis, hcover, -⟩ := hasSpecialPacketCompact hi nu hG hnu
  have hsw := rationalXiSquareIntegrable_of_upperBound rationalXiUpperBound F G hG S i hi nu hnu
    (L : Subgroup (rationalPoints G)) L.isOpen hLc hbasis hcover
    (K : Subgroup (rationalPoints G)) K.isOpen hK hPK N rho hrho
    (RationalDynamicSource.ambientHaar K hK)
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
    (chosenLeviModel theta.1) (rs theta.1) (d theta.1) (hd theta.1)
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
      (orbitRepresentative (chosenLeviModel theta.1) (a theta.1) (ha theta.1) (mu theta.1)
        theta.2)
      ((chosenLeviModel theta.1).splitCenter (a theta.1))
      ((chosenLeviModel theta.1).splitCenter_le_center (a theta.1) (ha theta.1)) (mu theta.1)
      (orbitRepresentative_isSquareIntegrable (chosenLeviModel theta.1) (a theta.1)
        (ha theta.1) (mu theta.1) theta.2) (Q theta)
  have hEO (h : rationalPoints G) :=
    SourcePacket.continuous_coefficient hG (chosenLeviModel theta.1) (rs theta.1) (d theta.1)
      (orbitRepresentative (chosenLeviModel theta.1) (a theta.1) (ha theta.1) (mu theta.1)
        theta.2)
      ((chosenLeviModel theta.1).splitCenter (a theta.1))
      ((chosenLeviModel theta.1).splitCenter_le_center (a theta.1) (ha theta.1)) (mu theta.1)
      (orbitRepresentative_isSquareIntegrable (chosenLeviModel theta.1) (a theta.1)
        (ha theta.1) (mu theta.1) theta.2) v h
  have hΞ (h : rationalPoints G) : 0 ≤ rationalXi hK hPK h :=
    (rationalXi_pos K.isOpen hK hPK h).le
  have hprod := integrable_prod_mul_of_le_weight (RationalDynamicSource.ambientHaar K hK)
    (SourceMeasure.normalizedOrbitMeasure (chosenLeviModel theta.1) (a theta.1) (ha theta.1)
      (hindex theta.1) (mu theta.1)
      (discreteSeriesClass ((chosenLeviModel theta.1).splitCenter (a theta.1))
        ((chosenLeviModel theta.1).splitCenter_le_center (a theta.1) (ha theta.1)) (mu theta.1)
        (orbitRepresentative (chosenLeviModel theta.1) (a theta.1) (ha theta.1) (mu theta.1)
          theta.2)
        (orbitRepresentative_isSquareIntegrable (chosenLeviModel theta.1) (a theta.1)
          (ha theta.1) (mu theta.1) theta.2)))
    (Space.continuous f) hΞ hint (Complex.continuous_conj.comp hD)
    (fun ω => Complex.continuous_conj.comp (LocallyConstant.continuous _))
    (fun h => Complex.continuous_conj.comp (hEO h))
    (fun ω h => (Complex.norm_conj _).trans_le (hc ω h))
  refine hprod.congr (Filter.Eventually.of_forall fun y => ?_)
  simp only [Function.comp_apply, map_mul]
  ring

variable (hi : IsMaximalSplitTorus i) (hnu : IsGenericCocharacter i nu)
  (hsw : SquareIntegrableWeight (RationalDynamicSource.ambientHaar K hK)
    (rationalXi hK hPK) (rationalHeight (F := F) rho))
  (hdelta : ∀ p : SemistandardSpectralIndex i, ModularNormalization p)
  (hT : ∀ (p : SemistandardSpectralIndex i)
    (A : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p)),
    IsSquareIntegrableModCentralSubgroup ((chosenLeviModel p).splitCenter (a p))
      ((chosenLeviModel p).splitCenter_le_center (a p) (ha p)) A.obj.representation (mu p) →
    HasTemperedCoefficients (rationalXi hK hPK) (rationalHeight (F := F) rho)
      ((normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj A.obj).representation)

set_option maxHeartbeats 2000000 in
/-- Formula (1) in the proof of Proposition VII.2.2, summed over the finite
support of a smooth family: the integral pairing of the weighted synthesis of
`f'` with a Schwartz function `f` whose Fourier components are the sections `w`
is the weighted sum of the component forms of `f'` and `w`. -/
theorem pairing_weightedSynthesis_eq_finsum
    (hn : GlobalForm.DensityNonnegative hG a ha mu rs Q)
    (hint : ∀ theta, WavePacketPairing.OrbitProductIntegrabilityStatement hG a ha mu d rs
      hindex Q hK hPK rho theta)
    (f' : rationalSemistandardThetaSmoothSections.{u, uV} a ha mu d)
    (f : RationalSchwartzSpace hK hPK rho)
    (w : ∀ theta, rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d theta)
    (hw : ∀ theta, (letI := SynthesisInverse.sourceHaar_isMulRightInvariant hG hK
      rationalSemistandardFourierFamily hG hi hnu hK hPK rho hsw a ha mu d hdelta hT f theta) =
        (w theta).val) :
    HarishChandraSchwartz.pairing (RationalDynamicSource.ambientHaar K hK)
        (GlobalSynthesis.weightedSynthesis hG a ha mu d rs hindex Q K hK f') f =
      ∑ᶠ theta, (GlobalSynthesis.sourceWeight hG rs K hK theta.1 : ℂ) *
        GlobalForm.componentForm hG a ha mu d rs hindex Q theta
          (rationalSemistandardThetaComponent a ha mu d theta f') (w theta) := by
  classical
  have hint1 (theta : RationalSemistandardTheta.{u, uV} a ha mu)
      (v : rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d theta) :
      Integrable (fun g => conj (GlobalSynthesis.componentPacket hG a ha mu d rs hindex Q theta
        v g) * f g) (RationalDynamicSource.ambientHaar K hK) := by
    refine ((hint theta v f).integral_prod_left).congr (Filter.Eventually.of_forall fun g => ?_)
    dsimp only
    rw [integral_mul_const, integral_conj]
    rfl
  have hpair (theta : RationalSemistandardTheta.{u, uV} a ha mu)
      (v : rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d theta) :
      HarishChandraSchwartz.pairing (RationalDynamicSource.ambientHaar K hK)
          (GlobalSynthesis.componentPacket hG a ha mu d rs hindex Q theta v) f =
        GlobalForm.componentForm hG a ha mu d rs hindex Q theta v (w theta) := by
    have hsm : (letI := SynthesisInverse.sourceHaar_isMulRightInvariant hG hK
        rationalSemistandardFourierFamily hG hi hnu hK hPK rho hsw a ha mu d hdelta hT f theta) ∈
          rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d theta := by
      rw [hw theta]
      exact (w theta).property
    have hsec : (⟨_, hsm⟩ : rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d theta) =
        w theta := Subtype.ext (hw theta)
    rw [← hsec]
    exact WavePacketPairing.packet_pairing_eq_componentForm hG a ha mu d rs hindex Q hK hPK rho
      hi hnu hsw hdelta hT theta hn (hint theta) v f hsm
  set s := f'.property.2.toFinset with hs
  have hsupp : (Function.support fun theta : RationalSemistandardTheta.{u, uV} a ha mu =>
      (GlobalSynthesis.sourceWeight hG rs K hK theta.1 : ℂ) *
        GlobalForm.componentForm hG a ha mu d rs hindex Q theta
          (rationalSemistandardThetaComponent a ha mu d theta f') (w theta)) ⊆ ↑s := by
    intro theta htheta
    rw [hs, Set.Finite.coe_toFinset]
    intro hzero
    apply htheta
    have h0 : rationalSemistandardThetaComponent a ha mu d theta f' = 0 := Subtype.ext hzero
    dsimp only
    rw [h0, map_zero, LinearMap.zero_apply, mul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsupp, GlobalSynthesis.weightedSynthesis_eq_sum,
    HarishChandraSchwartz.pairing_apply]
  have hpoint (g : rationalPoints G) :
      conj ((∑ theta ∈ s, (GlobalSynthesis.sourceWeight hG rs K hK theta.1 : ℂ) •
          GlobalSynthesis.componentPacket hG a ha mu d rs hindex Q theta
            (rationalSemistandardThetaComponent a ha mu d theta f')) g) * f g =
        ∑ theta ∈ s, (GlobalSynthesis.sourceWeight hG rs K hK theta.1 : ℂ) *
          (conj (GlobalSynthesis.componentPacket hG a ha mu d rs hindex Q theta
            (rationalSemistandardThetaComponent a ha mu d theta f') g) * f g) := by
    rw [Finset.sum_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun theta _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint),
    integral_finsetSum _ (fun theta _ => (hint1 theta _).const_mul _)]
  refine Finset.sum_congr rfl fun theta _ => ?_
  rw [integral_const_mul, ← HarishChandraSchwartz.pairing_apply, hpair]

end Pairing

set_option maxHeartbeats 4000000 in
/-- The inverse identity of Théorème VII.2.5 at the source compact and
measures gives its isometry at the same data. -/
theorem rationalSourceSynthesisIsometryReduction :
    RationalSourceSynthesisIsometryReductionStatement.{u, uV} := by
  intro hinvAll F _ _ _ _ G _ _ hG S i hi ν hν K hK hPK hvertex N _ ρ hρ T _ a ha _ _ _ _ mu _ _
    d hd hmu hindex C Q hQ _ hfin _ hspecial _ _ hmem hcompact hhaar hsw hn psi' psi
  have hinv := hinvAll F G hG S i hi ν hν K hK hPK hvertex N ρ hρ T a ha mu d hd hmu hindex C Q hQ
  let hdelta := rationalSemistandardModularNormalization hG hi
  have hT : ∀ (p : SemistandardSpectralIndex i)
      (A : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p)),
      IsSquareIntegrableModCentralSubgroup ((chosenLeviModel p).splitCenter (a p))
        ((chosenLeviModel p).splitCenter_le_center (a p) (ha p)) A.obj.representation (mu p) →
      HasTemperedCoefficients (rationalXi hK hPK) (rationalHeight (F := F) ρ)
        ((normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj
          A.obj).representation := fun p A hsq =>
    temperedInductionAt hK hPK ρ A _
      ((chosenLeviModel p).splitCenter_le_center (a p) (ha p)) (mu p)
      hG hi hν hspecial hρ hsq
  have hdense := (rationalSemistandardDensitySign hG hi a ha mu C.presentation Q).2
  have hF := SynthesisInverse.fourier_synthesis hG a ha mu d hindex C Q hK hPK ρ hi hfin hν
    hspecial hd hQ hmem hsw hdelta hT hcompact hhaar hn hdense hinv psi
  rw [GlobalForm.invariantGlobalForm_apply, GlobalForm.rawGlobalForm_finsum]
  exact pairing_weightedSynthesis_eq_finsum hG a ha mu d C.presentation hindex Q hK hPK ρ hi hν
    hsw hdelta hT hn
    (fun theta => orbitProductIntegrability_of_compact hG a ha mu d C.presentation hindex Q hK
      hPK ρ hi hν hρ hd theta)
    psi'.val _ (fun theta => rationalSemistandardThetaComponent a ha mu d theta psi.val)
    (fun theta => congrFun hF theta)

end Langlands.HarishChandraSchwartz
