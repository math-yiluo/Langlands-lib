import Langlands.Covering.KazhdanPatterson.KPJointArchRoot
import Langlands.Covering.KazhdanPatterson.KPLinearLevelTensor
import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinaryCutoff
import Langlands.Global.AdelicGLInverseTranspose

/-! # Ordinary tensor factors with finite right level -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 650000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Global Automorphic CompletionPadic Langlands.Unramified
open Langlands.BaseChange Langlands.Correspondence Langlands.TraceFormula
variable {K : Type} [Field K] [NumberField K]
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation
open scoped _root_.CategoryTheory.MonObj

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

open KPSphericalCuspidalFamily Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
set_option quotPrecheck false
local notation "H" => CanonicalL2 K 1
open GeneralLinearGroupPoints ArchimedeanGL ArchimedeanUnitary KPArchRadial RestrictedTensor
open RankTwoMoments AdelicBlockEisensteinGeometry
open scoped CompactlySupported
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (1 + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (1 + 1))
local notation "D" => FiniteAdelicGL K (1 + 1)
local notation "G" => AdelicGroupPoints K GLG
local notation "e" => adelicHomeomorph K (1 + 1)
local notation "j₀" => (e).symm.toMonoidHom.comp (AdelicGL.ofFinite K (1 + 1))
local notation "R" => canonicalL2BoundedRightAction hGL
local notation "M" => standardCompactPoints K (1 + 1)
variable (φ : SmoothCompactKernel K (1 + 1)) (b : CompactFiniteGLTest K (1 + 1))

/-- Tensor of a left compact invariant infinite factor with a finite test on scheme points. -/
def kpJointRootTensor : C_c(G, ℂ) :=
  let h := isAdelicTestFunction_adelicTestTensor K (1 + 1) (kpJointArchRoot φ) b
  ⟨⟨_, h.1.1⟩, h.2.1⟩

local notation "u" => kpJointRootTensor φ b

theorem kpJointRootTensor.regular : IsAdelicTestFunction K GLG u :=
  isAdelicTestFunction_adelicTestTensor K (1 + 1) (kpJointArchRoot φ) b

theorem kpJointRootTensor.left : LeftFixedAtInfinity M u := by
  intro k hk x
  have hm : (infiniteHomeomorph K (1 + 1)) k ∈ standardInfiniteCompact K (1 + 1) := by
    change k ∈ generalLinearStandardInfiniteCompact K (1 + 1)
    rw [← standardCompactPoints_comap_ofInfinite]
    exact hk
  change adelicTestTensor K (1 + 1) (kpJointArchRoot φ) b (e (ofInfinite K GLG k * x)) =
    adelicTestTensor K (1 + 1) (kpJointArchRoot φ) b (e x)
  unfold adelicTestTensor
  rw [map_mul, adelicHomeomorph_ofInfinite, map_mul (AdelicGL.infinite K (1 + 1)),
    map_mul (AdelicGL.finite K (1 + 1)), AdelicGL.infinite_ofInfinite,
    AdelicGL.finite_ofInfinite, one_mul]
  exact congrArg (· * b.val (AdelicGL.finite K (1 + 1) (e x))) (kpJointArchRoot.left φ ⟨_,hm⟩ _)

private theorem integrated_right_level {A S E : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [T2Space A] [LocallyCompactSpace A]
    [Group S] [TopologicalSpace S] [CompactSpace S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (m : Measure A) [m.IsHaarMeasure] (j : S →* A) (hj : Continuous j)
    (π : A →* (E →L[ℂ] E)) (hn : ∀ g x, ‖π g x‖ = ‖x‖)
    (f : A → ℂ) (hf : ∀ k g, f (g * j k) = f g)
    (B : E →L[ℂ] E) (hb : ∀ x, B x = ∫ g, f g • π g x ∂m) :
    B * fixedProjection (π.comp j) = B := by
  let σ := π.comp j
  have hr (k : S) (x : E) : B (σ k x) = B x := by
    have he := Langlands.Analysis.NormalizedAverage.map_mul_right_eq_self_of_isCompact m
      j.range (isCompact_range hj) (show j k ∈ j.range from ⟨k,rfl⟩)
    let F := fun g => f g • π g x
    have ht : (∫ g, F (g * j k) ∂m) = ∫ g, F g ∂m :=
      ((Homeomorph.mulRight (j k)).measurableEmbedding.integral_map F).symm.trans
        (congrArg (fun m₀ => ∫ g, F g ∂m₀) he)
    rw [hb, hb]
    refine Eq.trans ?_ ht
    apply integral_congr_ae
    filter_upwards with g
    unfold F
    rw [hf, map_mul, mul_apply_eq_comp]
    rfl
  have hfix : fixedProjection σ * star B = star B := by
    apply ContinuousLinearMap.ext
    intro x
    apply fixedProjection_eq_self
    intro k
    apply ext_inner_right ℂ
    intro y
    change inner ℂ (σ k (B.adjoint x)) y = inner ℂ (B.adjoint x) y
    have hn' : ∀ k x, ‖σ k x‖ = ‖x‖ := fun k => hn (j k)
    rw [inner_act_left hn', ContinuousLinearMap.adjoint_inner_left, hr,
      ContinuousLinearMap.adjoint_inner_left]
  have hs : star (fixedProjection σ) = fixedProjection σ := isSelfAdjoint_starProjection _
  simpa only [star_mul, star_star, hs] using congrArg star hfix

private theorem right_level : ∃ U : OpenSubgroup D, IsCompact (U : Set D) ∧
    ordinaryAction u * kpAmbientLevelProjection K 1 U = ordinaryAction u := by
  have := finiteAdelicGL_t2Space K (1 + 1)
  have := finiteAdelicGL_totallyDisconnectedSpace' K (1 + 1)
  let b' : HarmonicAnalysis.SchwartzBruhat D := ⟨b.val, b.val.isLocallyConstant, b.property⟩
  obtain ⟨U, -, hU, h⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance D {b'} ⊤
  let : CompactSpace U := isCompact_iff_compactSpace.mp hU
  let j := (j₀).comp U.toSubgroup.subtype
  have hj : Continuous j := (e).symm.continuous.comp
    ((AdelicGL.ofFinite K (1 + 1)).continuous.comp continuous_subtype_val)
  refine ⟨U, hU, integrated_right_level (Measure.haar : Measure G) j hj R
    (norm_canonicalL2RightAction hGL) u ?_ (ordinaryAction u) (fun x => rfl)⟩
  intro k x
  change adelicTestTensor K (1 + 1) (kpJointArchRoot φ) b (e (x * (e).symm (AdelicGL.ofFinite K (1 + 1) k.val))) =
    adelicTestTensor K (1 + 1) (kpJointArchRoot φ) b (e x)
  rw [map_mul, ContinuousMulEquiv.apply_symm_apply, (adelicTestTensor_ofFinite_mul _ _ _ _ _ _).2]
  exact congrArg (ArchimedeanGL.kernelToContinuousMap K (1 + 1) (kpJointArchRoot φ)
    (AdelicGL.infinite K (1 + 1) (e x)) * ·) ((h b' (Finset.mem_singleton_self _)).2 k
      (AdelicGL.finite K (1 + 1) (e x)))

variable [MeasurableSpace (InfiniteAdelicGL K (1 + 1))] [BorelSpace (InfiniteAdelicGL K (1 + 1))]
  (β : Measure (InfiniteAdelicGL K (1 + 1))) [β.IsHaarMeasure]
local notation "X" => integratedKernel β (kpAmbientArchAction K 1) (kpAmbientArchAction_unitary K 1) (kpJointArchRoot φ)

private theorem insert_level {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T P A B : E →L[ℂ] E) (c : ℂ) (hc : c ≠ 0) (ht : T * P = T) (hp : star P = P)
    (hb : B = c • (A * P)) : T * A.adjoint = (star c)⁻¹ • (T * B.adjoint) := by
  change T * star A = (star c)⁻¹ • (T * star B)
  rw [hb, star_smul, star_mul, hp, mul_smul_comm, ← mul_assoc, ht, inv_smul_smul₀ (star_ne_zero.mpr hc)]

theorem kpJointRootTensor.right_factor :
    ∃ (v : C_c(G, ℂ)) (z : ℂ), IsAdelicTestFunction K GLG v ∧ LeftFixedAtInfinity M v ∧
      ordinaryAction u * (X).adjoint = z • (ordinaryAction u * (ordinaryAction v).adjoint) := by
  obtain ⟨U,hU,ht⟩ := right_level φ b
  let w := CompactFiniteGLTest.subgroupIndicator K (1 + 1) U hU
  obtain ⟨c,hc,hv⟩ := kpAmbientLevelTensor_action K 1 (kpJointArchRoot φ) U hU β
  exact ⟨kpJointRootTensor φ w, (star c)⁻¹, kpJointRootTensor.regular φ w, kpJointRootTensor.left φ w,
    insert_level _ _ _ _ c hc ht (isSelfAdjoint_starProjection _) hv⟩

end Langlands.KazhdanPatterson
