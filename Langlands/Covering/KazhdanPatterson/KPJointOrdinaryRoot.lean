import Langlands.Covering.KazhdanPatterson.KPJointRootAction
import Langlands.Covering.KazhdanPatterson.KPJointTensorPullback

/-! # Ordinary two-test presentation with outside invariance -/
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
local notation "M" => standardCompactPoints K (1 + 1)
open KTheory GlobalClassFieldTheory.Reciprocity IsDedekindDomain Langlands.ClassFieldTheory.Global.Artin
open NumberField hiding FinitePlace InfinitePlace
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable (n : ℕ) [NeZero n] (V : Finset (FinitePlace K))
open Langlands.HarmonicAnalysis _root_.MeasureTheory.Measure
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
local notation "Y" => FiniteAdelicGL K 2
private local instance : T2Space Y := finiteAdelicGL_t2Space K 2
private local instance : LocallyCompactSpace Y := (finiteHomeomorph K 2).symm.toHomeomorph.isOpenEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Y :=
  (finiteHomeomorph K 2).symm.toHomeomorph.secondCountableTopology

private theorem tail_mul {U A : Type} [Group U] [Group A] {S : Type} [Fintype S]
    {L : S → Type} [∀ i, Group (L i)] {q : U × (∀ i, L i) →* A} {k : A → ℂ}
    {f : ∀ i, L i → ℂ} (h : kpJointTensorPullback q k f) (u : U) (a : A) :
    k (q (u,1) * a) = k a := by
  by_cases ha : a ∈ Set.range q
  · obtain ⟨⟨t,g⟩,rfl⟩ := ha
    rw [← map_mul, Prod.mk_mul_mk, one_mul, h.2, h.2]
  · have he : k (q (u,1) * a) = 0 := by
      by_contra hn
      obtain ⟨y,hy⟩ := h.1 _ hn
      exact ha ⟨(u,1)⁻¹ * y, by rw [map_mul, map_inv, hy, inv_mul_cancel_left]⟩
    exact he.trans (by symm; by_contra hn; exact ha (h.1 _ hn))

local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) 2
local notation "W" => {v : FinitePlace K // v ∉ V}
variable (hv : ∀ w : {v : FinitePlace K // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
    (f : ∀ v : V, SchwartzBruhat (GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.val).Completion))
    (φ : SmoothCompactKernel K (1 + 1))
local notation "k" => finiteLinearTensor (kpJointFiniteLinear V (fun v => f v))
variable (hf : IsLocallyConstant (finiteLinearTensor (kpJointFiniteLinear V (fun v => f v))) ∧
    HasCompactSupport (finiteLinearTensor (kpJointFiniteLinear V (fun v => f v))))
local notation "w₀" => (⟨⟨k, hf.1⟩, hf.2⟩ : CompactFiniteGLTest K (1 + 1))

/-- The ordinary first factor at the selected places, with spherical units elsewhere. -/
def kpJointOrdinaryRoot : C_c(G, ℂ) := kpJointRootTensor φ w₀

local notation "u" => kpJointOrdinaryRoot V f φ hf

include hv in
private theorem outside_value (w : W) (g : sphericalOpenSubgroup (padicField w.val) 1) :
    ∃ y : Y, (e).symm (AdelicGL.ofFinite K (1 + 1) y) = kpLinearPlaceMap K 1 w.val g.val ∧
      ∀ a : Y, k (y * a) = k a := by
  have ht : kpTraceLinearCoordinate w.val g.val ∈ J (.inl w.val) := by
    rw [adelicTameLinearLevel, ite_eq_left (hv w)]
    exact kpTraceLinearCoordinate.integral w.val g.val g.property
  let t : J (.inl w.val) := ⟨_,ht⟩
  have hg : Matrix.GeneralLinearGroup.map (adicComparison w.val).toRingHom t.val = g.val := by
    apply Units.ext
    refine Matrix.ext fun i j => ?_
    exact (adicComparison w.val).apply_symm_apply (g.val i j)
  refine ⟨kpJointLinearMap n V (Pi.mulSingle w t,1), ?_,
    tail_mul (kpJointTensorPullback.linear (V := V) hv (fun v => f v)) (Pi.mulSingle w t)⟩
  exact (kpJointLinearMap_tail_single n V w t).trans (congrArg (kpLinearPlaceMap K 1 w.val) hg)

include hv in
theorem kpJointOrdinaryRoot.outside : LeftFixedOutside V u := by
  intro w g x
  obtain ⟨y,hy,hy'⟩ := outside_value n V hv f w g
  rw [← hy]
  change adelicTestTensor K (1 + 1) (kpJointArchRoot φ) w₀ (e ((e).symm (AdelicGL.ofFinite K (1 + 1) y) * x)) =
    adelicTestTensor K (1 + 1) (kpJointArchRoot φ) w₀ (e x)
  rw [map_mul, ContinuousMulEquiv.apply_symm_apply, (adelicTestTensor_ofFinite_mul _ _ _ _ _ _).1]
  exact congrArg (ArchimedeanGL.kernelToContinuousMap K (1 + 1) (kpJointArchRoot φ)
    (AdelicGL.infinite K (1 + 1) (e x)) * ·) (hy' (AdelicGL.finite K (1 + 1) (e x)))

variable [MeasurableSpace (FiniteAdelicGL K 2)] [BorelSpace (FiniteAdelicGL K 2)]
    (ν : Measure (FiniteAdelicGL K 2)) [ν.IsHaarMeasure]
    [∀ w : V, MeasurableSpace (GeneralLinear 2 (HeightOneSpectrum.adicAbv K w.val).Completion)]
    [∀ w : V, BorelSpace (GeneralLinear 2 (HeightOneSpectrum.adicAbv K w.val).Completion)]
    (m : ∀ w : V, Measure (GeneralLinear 2 (HeightOneSpectrum.adicAbv K w.val).Completion))
    [∀ w, (m w).IsHaarMeasure]
variable (b : ∀ w : FinitePlace K, FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
    (hb : ∀ w, Continuous (b w) ∧ Continuous (b w).symm)
    (hbK : ∀ w (x : K), b w (algebraMap K _ x) = algebraMap K _ x)
private local instance : SecondCountableTopology (InfiniteAdelicGL K (1 + 1)) := infiniteGL_secondCountableTopology K 2
variable [MeasurableSpace (InfiniteAdelicGL K (1 + 1))] [BorelSpace (InfiniteAdelicGL K (1 + 1))]
    (β : Measure (InfiniteAdelicGL K (1 + 1))) [β.IsHaarMeasure]
variable [CompactSpace (AdeleQuotient K)]
local notation "B" => kpAmbientTest K 1 V b hb m β φ f
local notation "s₀" => (kpJointLinearMass n V ν m hv : ℂ)

private theorem scale_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (T A X Z : E →L[ℂ] E) (a r z : ℂ) (F₀ : E → E)
    (h : ∀ x, T x = a • F₀ x) (h' : ∀ x, F₀ x = r • (A * X.adjoint) x)
    (hz : A * X.adjoint = z • (A * Z.adjoint)) : ∃ d : ℂ, T = d • (A * Z.adjoint) := by
  refine ⟨a * r * z,?_⟩
  apply ContinuousLinearMap.ext
  intro x
  rw [h, h', hz, _root_.smul_apply, _root_.smul_apply, smul_smul, smul_smul]

local notation "X" => integratedKernel β (kpAmbientArchAction K 1) (kpAmbientArchAction_unitary K 1) (kpJointArchRoot φ)

include hv ν hbK in
private theorem root_scale (z : ℂ) (v : C_c(G, ℂ))
    (hz : ordinaryAction u * (X).adjoint = z • (ordinaryAction u * (ordinaryAction v).adjoint)) :
    ∃ d : ℂ, B = d • (ordinaryAction u * (ordinaryAction v).adjoint) := by
  have hi : Integrable k ν := hf.1.continuous.integrable_of_hasCompactSupport hf.2
  have h1 := kpAmbientTest.selected_finite n V ν m hv b hb hbK f β φ hf.1.continuous hi
  have h2 := kpJointRootTensor.square φ w₀ β ν hi
  exact scale_pair (E := ↥H) B (ordinaryAction u) X (ordinaryAction v) s₀ _ z
    (fun x => kpJointLinearFinite ν k hi (kpJointArchSquare β φ x)) h1 h2 hz

include hv ν hbK hf in
theorem kpAmbientTest.two_tests :
    ∃ (p v : C_c(G, ℂ)) (a : ℂ), IsAdelicTestFunction K GLG p ∧ LeftFixedAtInfinity M p ∧
      LeftFixedOutside V p ∧ IsAdelicTestFunction K GLG v ∧ LeftFixedAtInfinity M v ∧
      B = a • (ordinaryAction p * (ordinaryAction v).adjoint) := by
  obtain ⟨v,z,hr,hl,hz⟩ := kpJointRootTensor.right_factor φ w₀ β
  obtain ⟨d,hd⟩ := root_scale n V hv f φ hf ν m b hb hbK β z v hz
  exact ⟨u,v,d,kpJointRootTensor.regular φ w₀,kpJointRootTensor.left φ w₀,
    kpJointOrdinaryRoot.outside n V hv f φ hf,hr,hl,hd⟩

end Langlands.KazhdanPatterson
