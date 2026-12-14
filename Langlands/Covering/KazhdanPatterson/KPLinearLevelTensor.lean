import Langlands.Covering.KazhdanPatterson.KPRankTwoFixedLevelTraceClass
import Langlands.TraceFormula.GeneralLinearDiscreteTraceClassStatement
import Langlands.TraceFormula.CuspidalArchimedeanTraceClass
import Langlands.TraceFormula.GeneralLinearTensorCuspidalHilbertSchmidtPositiveRank
import Langlands.TraceFormula.CompactSmoothAdelicGLTestConvolution
import Langlands.TraceFormula.L2Factorization.AdelicSetting
noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open GroupSchemeFunctions DiscreteHeckeIsolation OperatorDeterminantSlice CompletionPadic
open Langlands.Unramified Langlands.Correspondence Langlands.Analysis.OperatorIdeals

attribute [local instance] associatedSpectrumRationalGroup associatedSpectrumContinuousGroup
  associatedSpectrumSmoothGroup associatedSpectrumFormsGroup associatedSpectrumStableGroup
  associatedSpectrumOperatorGroup

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
open NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity RestrictedTensor
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
set_option maxHeartbeats 2200000
set_option quotPrecheck false
set_option Elab.async false
variable (K : Type) [Field K] [NumberField K] (r : ℕ)
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
local notation "eGL" => GeneralLinearGroupPoints.adelicHomeomorph K (r + 1)
local notation "L₂" => Lp ℂ 2 (canonicalMeasure K GLG)
local notation "R" => canonicalL2BoundedRightAction hGL
open Langlands.HarmonicAnalysis ArchimedeanGL
attribute [local instance] ambientSphericalComplete
open ArchimedeanUnitary
open Langlands.Analysis
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000

private theorem integral_level_tensor {A G D S : Type} [Group A] [Group G] [Group D]
    [TopologicalSpace A] [TopologicalSpace G] [TopologicalSpace D] [IsTopologicalGroup D]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology A] [SecondCountableTopology D]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]
    (e : A ≃ₜ* G × D) (π : A →* (S →L[ℂ] S)) (hn : ∀ a x, ‖π a x‖ = ‖x‖)
    (hc : ∀ x, Continuous fun a => π a x)
    (mInf : Measure G) [SigmaFinite mInf] (mFin : Measure D) [mFin.IsHaarMeasure] [SigmaFinite mFin]
    (m : Measure A) (he : MeasurePreserving e.symm (mInf.prod mFin) m)
    (f : G → ℂ) (U : OpenSubgroup D) (hU : IsCompact (U : Set D))
    (w : A → ℂ) (hw : Integrable w m)
    (heq : ∀ a, w a = f (e a).1 * (U : Set D).indicator (fun _ => (1 : ℂ)) (e a).2)
    (x : S) :
    (∫ a, w a • π a x ∂m) =
      ∫ g, f g • π (e.symm (g, 1)) ((mFin.real (U : Set D) : ℂ) •
        fixedProjection ((π.comp (e.symm.toMonoidHom.comp (MonoidHom.inr G D))).comp
          U.toSubgroup.subtype) x) ∂mInf := by
  let τ := π.comp (e.symm.toMonoidHom.comp (MonoidHom.inr G D))
  have hτn (d : D) := hn (e.symm ((1 : G), d))
  have hτc (y : S) : Continuous (fun d => τ d y) :=
    (hc y).comp (e.symm.continuous.comp (continuous_const.prodMk continuous_id))
  have hτm (y : S) : AEStronglyMeasurable (fun d => τ d y) mFin :=
    (hτc y).aestronglyMeasurable
  let b := (U : Set D).indicator (fun _ => (1 : ℂ))
  have hb : Integrable b mFin := (integrable_indicator_iff U.isOpen.measurableSet).mpr
    (integrableOn_const hU.measure_ne_top)
  have hB : (∫ d, b d • τ d x ∂mFin) = (mFin.real (U : Set D) : ℂ) •
      fixedProjection (τ.comp U.toSubgroup.subtype) x := by
    rw [Complex.coe_smul]
    exact DFunLike.congr_fun (integratedIsometricAction_indicator_subgroup mFin τ hτn hτm
      U.toSubgroup U.isOpen.measurableSet hb) x
  let F : A → S := fun a => w a • π a x
  have hFi : Integrable F m := isometricActionIntegrand_integrable m π hn
    (fun y => (hc y).aestronglyMeasurable) w hw x
  change (∫ a, F a ∂m) = _
  have hEmb := e.symm.toHomeomorph.measurableEmbedding
  rw [← he.integral_comp hEmb]
  change (∫ p, (F ∘ e.symm) p ∂(mInf.prod mFin)) = _
  rw [integral_prod _ ((he.integrable_comp_emb hEmb).mpr hFi)]
  apply integral_congr_ae
  exact .of_forall fun g => by
    have hp (d : D) : π (e.symm (g,d)) x = π (e.symm (g,1)) (τ d x) := by
      change _ = (π (e.symm (g,1)) * π (e.symm (1,d))) x
      rw [← map_mul, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
    have hF (d : D) : (F ∘ e.symm) (g,d) = f g • π (e.symm (g,1)) (b d • τ d x) := by
      simp only [Function.comp_def, F, heq, e.apply_symm_apply, hp, map_smul, mul_smul, b]
    simp_rw [hF, integral_smul, (π (e.symm (g,1))).integral_comp_comm
      (isometricActionIntegrand_integrable mFin τ hτn hτm b hb x), hB]
    rfl

variable (ψ : SmoothCompactKernel K (r+1)) (U : OpenSubgroup (FiniteAdelicGL K (r+1)))
  (hU : IsCompact (U : Set (FiniteAdelicGL K (r+1))))

/-- A smooth test with finite part the unnormalized indicator of a compact open level. -/
def kpAmbientLevelTensor : AdelicGroupPoints K GLG → ℂ := fun g =>
  adelicTestTensor K (r+1) ψ (CompactFiniteGLTest.subgroupIndicator K (r+1) U hU) ((eGL) g)

theorem kpAmbientLevelTensor_test : IsAdelicTestFunction K GLG (kpAmbientLevelTensor K r ψ U hU) :=
  isAdelicTestFunction_adelicTestTensor K (r+1) ψ _

theorem kpAmbientLevelTensor_integrable : Integrable (kpAmbientLevelTensor K r ψ U hU)
    (Measure.haar : Measure (AdelicGroupPoints K GLG)) := by
  let T := CompactSmoothAdelicGLTest.tensor K (r+1) ψ (CompactFiniteGLTest.subgroupIndicator K (r+1) U hU)
  have hc : Continuous (kpAmbientLevelTensor K r ψ U hU) :=
    (CompactSmoothAdelicGLTest.continuous K (r+1) T).comp (eGL).continuous
  exact hc.integrable_of_hasCompactSupport (kpAmbientLevelTensor_test K r ψ U hU).2.1

variable [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (ν : Measure (InfiniteAdelicGL K (r+1))) [ν.IsHaarMeasure]

/-- The factor left by averaging is the finite volume of the level, in the Haar
normalization determined by the global and archimedean measures. -/
theorem kpAmbientLevelTensor_action :
    ∃ c : ℂ, c ≠ 0 ∧ canonicalIntegratedAction K GLG hGL (kpAmbientLevelTensor K r ψ U hU)
      (kpAmbientLevelTensor_integrable K r ψ U hU) = c •
      (integratedKernel ν (kpAmbientArchAction K r) (kpAmbientArchAction_unitary K r) ψ *
        kpAmbientLevelProjection K r U) := by
  let : SecondCountableTopology (InfiniteAdelicGL K (r+1)) := infiniteGL_secondCountableTopology K (r+1)
  let eD := (GeneralLinearGroupPoints.finiteHomeomorph K (r+1)).symm.toHomeomorph
  let : LocallyCompactSpace (FiniteAdelicGL K (r+1)) := eD.isOpenEmbedding.locallyCompactSpace
  let : SecondCountableTopology (FiniteAdelicGL K (r+1)) := eD.secondCountableTopology
  let : T2Space (FiniteAdelicGL K (r+1)) := finiteAdelicGL_t2Space K (r+1)
  let : MeasurableSpace (FiniteAdelicGL K (r+1)) := borel _
  let : BorelSpace (FiniteAdelicGL K (r+1)) := ⟨rfl⟩
  let e := (eGL).trans (AdelicGL.split K (r+1))
  obtain ⟨mFin, hmFin, hprod⟩ := exists_second_factor_haar e ν Measure.haar
  let : mFin.IsHaarMeasure := hmFin
  let c : ℂ := mFin.real (U : Set (FiniteAdelicGL K (r+1)))
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ne_of_gt (Langlands.Hecke.HeckeAlgebra.compactOpen_mass_pos mFin U hU))
  refine ⟨c, hc, ContinuousLinearMap.ext fun x => ?_⟩
  have heq (a : AdelicGroupPoints K GLG) : kpAmbientLevelTensor K r ψ U hU a =
      ψ.val.val (e a).1 * (U : Set (FiniteAdelicGL K (r+1))).indicator (fun _ => (1 : ℂ)) (e a).2 := by
    unfold kpAmbientLevelTensor adelicTestTensor
    rw [CompactFiniteGLTest.subgroupIndicator_apply]
    rfl
  let B := integratedKernel ν (kpAmbientArchAction K r) (kpAmbientArchAction_unitary K r) ψ
  have h := integral_level_tensor e R (norm_canonicalL2RightAction hGL)
    (continuous_canonicalL2RightAction_orbit hGL) ν mFin Measure.haar hprod ψ.val.val U hU
    _ (kpAmbientLevelTensor_integrable K r ψ U hU) heq x
  change _ = B (c • kpAmbientLevelProjection K r U x) at h
  exact h.trans (map_smul B c _)

local notation "Disc" => discreteSpectrum K GLG hGL

theorem kpAmbientLevelTensor_traceClass
    (h : IsTraceClass (canonicalDiscreteIntegratedAction K GLG hGL (kpAmbientLevelTensor K r ψ U hU)
      (kpAmbientLevelTensor_integrable K r ψ U hU))) :
    IsTraceClass ((Disc).orthogonalProjectionOnto ∘L
      (integratedKernel ν (kpAmbientArchAction K r) (kpAmbientArchAction_unitary K r) ψ *
        kpAmbientLevelProjection K r U) ∘L (Disc).subtypeL) := by
  obtain ⟨c, hc, he⟩ := kpAmbientLevelTensor_action K r ψ U hU ν
  unfold canonicalDiscreteIntegratedAction at h
  rw [he, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul] at h
  have hu := isTraceClass_smul c⁻¹ _ h
  rw [inv_smul_smul₀ hc] at hu
  exact hu

private theorem tc_of_discrete (h : GeneralLinearDiscreteTraceClassStatement)
    (hc : IsCompact (U : Set (FiniteAdelicGL K (r+1)))) :
    IsTraceClass ((Disc).orthogonalProjectionOnto ∘L
      (integratedKernel ν (kpAmbientArchAction K r) (kpAmbientArchAction_unitary K r) ψ *
        kpAmbientLevelProjection K r U) ∘L (Disc).subtypeL) :=
  kpAmbientLevelTensor_traceClass K r ψ U hc ν (h K (r+1) (Nat.succ_pos _) hGL _
    (kpAmbientLevelTensor_test K r ψ U hc) (kpAmbientLevelTensor_integrable K r ψ U hc))

section RankTwo
open RankTwoMoments
local notation "D₂" => discreteSpectrum K
  (GroupScheme.GeneralLinear.groupScheme (Fin (1+1)) (CommRingCat.of K))
  (isConnectedReductive_generalLinear K (Fin (1+1)))

private theorem level_discrete_tc_iff (B : CanonicalL2 K 1 →L[ℂ] CanonicalL2 K 1) :
    IsTraceClass (ordinaryDiscrete (K := K) B) ↔
      IsTraceClass ((D₂).orthogonalProjectionOnto ∘L B ∘L (D₂).subtypeL) := by
  unfold ordinaryDiscrete
  norm_num only

/-- The discrete trace-class assertion for general linear groups suffices at level. -/
theorem kpRankTwoFixedLevelTraceClass_of_discrete
    (h : GeneralLinearDiscreteTraceClassStatement) : KPRankTwoFixedLevelTraceClassStatement := by
  intro F _ _ _ _ m _ f L hL
  rw [level_discrete_tc_iff]
  exact tc_of_discrete F 1 f L m h hL

end RankTwo
end Langlands.KazhdanPatterson
