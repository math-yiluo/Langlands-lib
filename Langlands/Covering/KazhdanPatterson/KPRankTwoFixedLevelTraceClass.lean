import Langlands.Covering.KazhdanPatterson.KPLinearAmbientLevel
import Langlands.Covering.KazhdanPatterson.KPRankTwoOperatorComparison
import Langlands.Representation.Unitary.DiscretePartHilbertSum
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
open RankTwoMoments ArchimedeanUnitary ArchimedeanGL Langlands.HarmonicAnalysis
attribute [local instance] closureComplete ambientSphericalComplete
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000

/-- Smooth archimedean kernels at compact open level on the ordinary discrete spectrum. -/
def KPRankTwoFixedLevelTraceClassStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [MeasurableSpace (InfiniteAdelicGL K 2)]
    [BorelSpace (InfiniteAdelicGL K 2)] (ν : Measure (InfiniteAdelicGL K 2)) [ν.IsHaarMeasure]
    (ψ : SmoothCompactKernel K 2) (U : OpenSubgroup (FiniteAdelicGL K 2)),
    IsCompact (U : Set (FiniteAdelicGL K 2)) →
    IsTraceClass (ordinaryDiscrete (K := K)
      (integratedKernel ν (kpAmbientArchAction K 1) (kpAmbientArchAction_unitary K 1) ψ *
        kpAmbientLevelProjection K 1 U))

private theorem compression_sandwich {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (D : Submodule ℂ H) [CompleteSpace D] (Q T B L : H →L[ℂ] H)
    (hq : Commute D.starProjection Q) (ht : Commute D.starProjection T) (hl : L * T = T)
    (hc : IsTraceClass (D.orthogonalProjectionOnto ∘L (B * L) ∘L D.subtypeL)) :
    IsTraceClass (D.orthogonalProjectionOnto ∘L (Q * (B * T)) ∘L D.subtypeL) := by
  let C := fun M : H →L[ℂ] H => D.orthogonalProjectionOnto ∘L M ∘L D.subtypeL
  have he : C (Q * (B * T)) = ((C Q).comp (C (B * L))).comp (C T) := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    have hp (z : H) : D.starProjection (Q (D.starProjection z)) = D.starProjection (Q z) := by
      have h : Q (D.starProjection z) = D.starProjection (Q z) := DFunLike.congr_fun hq.symm.eq z
      rw [h, Submodule.starProjection_eq_self_iff.mpr (D.starProjection_apply_mem _)]
    have hx : D.starProjection (T x.val) = T x.val :=
      (DFunLike.congr_fun ht.eq x.val).trans (congrArg T (Submodule.starProjection_eq_self_iff.mpr x.property))
    have hy : L (T x.val) = T x.val := DFunLike.congr_fun hl x.val
    change D.starProjection (Q (B (T x.val))) =
      D.starProjection (Q (D.starProjection (B (L (D.starProjection (T x.val))))))
    rw [hp, hx, hy]
  rw [show D.orthogonalProjectionOnto ∘L (Q * (B * T)) ∘L D.subtypeL = _ from he]
  exact isTraceClass_sandwich _ _ _ hc

section
variable (r : ℕ)
variable (K : Type) [Field K] [NumberField K]
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
local notation "R" => canonicalL2BoundedRightAction hGL
local notation "D" => discreteSpectrum K GLG hGL

private theorem discrete_comm (a : AdelicGroupPoints K GLG) : Commute (D).starProjection (R a) := by
  have hn : ∀ a x, ‖R a x‖ = ‖x‖ := norm_canonicalL2RightAction hGL
  have h := Langlands.Analysis.discretePart_invariant
    (canonicalL2RightAction K GLG centralSplitTorusCharacter hGL) (norm_canonicalL2RightAction hGL)
  exact (comp_starProjection_of_adjoint D (R a) (R a⁻¹) (inner_act_left hn a) (h a) (h a⁻¹)).symm

variable (V : Finset (Global.FinitePlace K))
local notation "Q" => kpAmbientSphericalProjection K r V

private theorem discrete_comm_projection : Commute (D).starProjection Q := by
  have hf (x : Lp ℂ 2 (canonicalMeasure K GLG)) (a : AdelicGroupPoints K GLG) (ha : R a x = x) :
      R a ((D).starProjection x) = (D).starProjection x :=
    (DFunLike.congr_fun (discrete_comm r K a).symm.eq x).trans (congrArg (D).starProjection ha)
  have hm (x : Lp ℂ 2 (canonicalMeasure K GLG)) (hx : x ∈ kpAmbientSphericalSpace K r V) :
      (D).starProjection x ∈ kpAmbientSphericalSpace K r V := by
    constructor
    · intro k
      have hk : kpAmbientArchAction K r k.val x = x := hx.1 k
      unfold kpAmbientArchAction at hk ⊢
      rw [MonoidHom.comp_apply] at hk ⊢
      exact hf x _ hk
    · exact fun v hv g hg => hf x (kpLinearPlaceMap K r v g) (hx.2 v hv g hg)
  exact comp_starProjection_of_adjoint (kpAmbientSphericalSpace K r V) (D).starProjection
    (D).starProjection (Submodule.inner_starProjection_left_eq_right D) hm hm

variable (E : ∀ w : Global.FinitePlace K, FiniteCompletion K w ≃+* (NumberField.HeightOneSpectrum.adicAbv K w).Completion)
  (hE : ∀ w, Continuous (E w) ∧ Continuous (E w).symm)

local notation "G₀" => fun w : V => GeneralLinear (r + 1)
  (NumberField.HeightOneSpectrum.adicAbv K w.val).Completion
local notation "ι₀" => fun w : V => kpLinearTestPlace w.val (E w.val) r

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

open scoped Classical
variable [∀ w : V, MeasurableSpace (GeneralLinear (r + 1) (NumberField.HeightOneSpectrum.adicAbv K w.val).Completion)]
  [∀ w : V, BorelSpace (GeneralLinear (r + 1) (NumberField.HeightOneSpectrum.adicAbv K w.val).Completion)]
  (m : ∀ w : V, Measure (GeneralLinear (r + 1) (NumberField.HeightOneSpectrum.adicAbv K w.val).Completion))
  [∀ w, (m w).IsHaarMeasure]

local notation "hcR" => fun w : V => kpAmbientTestPlace_continuous K r w.val (E w.val) (hE w.val)
local notation "hnR" => norm_canonicalL2RightAction hGL
local notation "T" => kpAmbientTestProduct K r V E hE m
variable [MeasurableSpace (InfiniteAdelicGL K (r + 1))] [BorelSpace (InfiniteAdelicGL K (r + 1))]
  (ν : Measure (InfiniteAdelicGL K (r + 1))) [ν.IsHaarMeasure]
local notation "A" => integratedKernel ν (kpAmbientArchAction K r) (kpAmbientArchAction_unitary K r)

private theorem discrete_test_reduction
    (h : ∀ (ψ : SmoothCompactKernel K (r+1)) (U : OpenSubgroup (FiniteAdelicGL K (r+1))),
      IsCompact (U : Set (FiniteAdelicGL K (r+1))) → IsTraceClass
        ((D).orthogonalProjectionOnto ∘L (A ψ * kpAmbientLevelProjection K r U) ∘L (D).subtypeL))
    (φ : SmoothCompactKernel K (r+1)) (f : ∀ w, SchwartzBruhat ((G₀) w)) :
    IsTraceClass ((D).orthogonalProjectionOnto ∘L kpAmbientTest K r V E hE m ν φ f ∘L (D).subtypeL) := by
  obtain ⟨U, hU, hL⟩ := exists_kpAmbientTestProduct_level K r V E hE m f
  have hq := discrete_comm_projection r K V
  have ht : Commute (D).starProjection (T f) := kpFiniteTestProduct_comm (G := G₀) m R ι₀ hnR hcR f _
    (fun p g => (discrete_comm r K ((ι₀) p g)).eq)
  rw [kpAmbientTest_eq]
  exact compression_sandwich D Q (T f * Q) (A (correlation ν φ)) (kpAmbientLevelProjection K r U)
    hq (ht.mul_right hq) hL (h _ U hU)


end
variable (K : Type) [Field K] [NumberField K] (V : Finset (Global.FinitePlace K))
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (1+1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (1+1))
local notation "D" => discreteSpectrum K GLG hGL

private theorem discrete_tc_iff (B : CanonicalL2 K 1 →L[ℂ] CanonicalL2 K 1) :
    IsTraceClass (ordinaryDiscrete (K := K) B) ↔
      IsTraceClass ((D).orthogonalProjectionOnto ∘L B ∘L (D).subtypeL) := by
  unfold ordinaryDiscrete
  norm_num only

variable (E : ∀ w : Global.FinitePlace K, FiniteCompletion K w ≃+* (NumberField.HeightOneSpectrum.adicAbv K w).Completion)
  (hE : ∀ w, Continuous (E w) ∧ Continuous (E w).symm)

local notation "G₀" => fun w : V => GeneralLinear 2
  (NumberField.HeightOneSpectrum.adicAbv K w.val).Completion

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

open scoped Classical
section DiscreteTest
variable [∀ w : V, MeasurableSpace (GeneralLinear 2 (NumberField.HeightOneSpectrum.adicAbv K w.val).Completion)]
  [∀ w : V, BorelSpace (GeneralLinear 2 (NumberField.HeightOneSpectrum.adicAbv K w.val).Completion)]
  (m : ∀ w : V, Measure (GeneralLinear 2 (NumberField.HeightOneSpectrum.adicAbv K w.val).Completion))
  [∀ w, (m w).IsHaarMeasure]

variable [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
  (ν : Measure (InfiniteAdelicGL K 2)) [ν.IsHaarMeasure]

theorem kpAmbientTest_discrete_traceClass (h : KPRankTwoFixedLevelTraceClassStatement)
    (φ : SmoothCompactKernel K 2) (f : ∀ w, SchwartzBruhat ((G₀) w)) :
    IsTraceClass (ordinaryDiscrete (K := K) (kpAmbientTest K 1 V E hE m ν φ f)) := by
  rw [discrete_tc_iff]
  refine discrete_test_reduction 1 K V E hE m ν ?_ φ f
  intro ψ U hU
  have hh := h K ν ψ U hU
  rw [discrete_tc_iff] at hh
  exact hh

end DiscreteTest
variable [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
  (ν : Measure (InfiniteAdelicGL K 2)) [ν.IsHaarMeasure]

section Ordinary
variable [CompactSpace (AdeleQuotient K)]
  (S : CuspidalOperatorRealization K 1) (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)

/-- The actual smooth tests realize the ordinary trace whenever one of the
specified kernels detects the distinguished closure. -/
theorem kpAmbientTest_ordinaryTrace (h : KPRankTwoFixedLevelTraceClassStatement)
    (φ : SmoothCompactKernel K 2) :
    letI : ∀ w : V, MeasurableSpace ((G₀) w) := fun _ => borel _
    haveI : ∀ w : V, BorelSpace ((G₀) w) := fun _ => ⟨rfl⟩
    ∀ m₀ : ∀ w : V, Measure ((G₀) w), [∀ w, (m₀ w).IsHaarMeasure] →
    (∃ f, operatorTrace (kpLinearCompression K 1 (kpAmbientTest K 1 V E hE m₀ ν φ f) ⟨S, hS⟩) ≠ 0) →
    IsRankTwoOrdinaryTrace S hS V E hE m₀ (fun f l => operatorTrace (ordinaryDiscrete (K := K)
      (ordinaryWordOperator (K := K) V l * kpAmbientTest K 1 V E hE m₀ ν φ f))) := by
  let : ∀ w : V, MeasurableSpace ((G₀) w) := fun _ => borel _
  have : ∀ w : V, BorelSpace ((G₀) w) := fun _ => ⟨rfl⟩
  intro m₀ hm₀ hne
  refine ⟨kpAmbientTest K 1 V E hE m₀ ν φ, kpLinearArchSquare S hS ν V φ, ?_, hne, fun f => ?_⟩
  · intro p g
    exact (kpLinearArchSquare_comm S hS ν V φ p.val p.property
      (Matrix.GeneralLinearGroup.map (E p.val).symm.toRingHom g)).eq
  · exact ⟨kpAmbientTest_outside K 1 V E hE m₀ ν φ f,
      kpAmbientTest_discrete_traceClass K V E hE m₀ ν h φ f,
      kpAmbientTest_compression_traceClass K 1 S hS V E hE m₀ ν φ f,
      kpAmbientTest_compression K 1 S hS V E hE m₀ ν φ f, fun _ => rfl⟩

/-- At every level with a nonzero spherical projection, a common smooth kernel
can be chosen before varying the finite tests and outside words. -/
theorem exists_kpAmbientTest_ordinaryTrace (h : KPRankTwoFixedLevelTraceClassStatement)
    (hne : kpLinearSphericalProjection S hS V ≠ 0) :
    letI : ∀ w : V, MeasurableSpace ((G₀) w) := fun _ => borel _
    haveI : ∀ w : V, BorelSpace ((G₀) w) := fun _ => ⟨rfl⟩
    ∀ m₀ : ∀ w : V, Measure ((G₀) w), [∀ w, (m₀ w).IsHaarMeasure] →
    ∃ φ : SmoothCompactKernel K 2, IsRankTwoOrdinaryTrace S hS V E hE m₀
      (fun f l => operatorTrace (ordinaryDiscrete (K := K)
        (ordinaryWordOperator (K := K) V l * kpAmbientTest K 1 V E hE m₀ ν φ f))) := by
  let : ∀ w : V, MeasurableSpace ((G₀) w) := fun _ => borel _
  have : ∀ w : V, BorelSpace ((G₀) w) := fun _ => ⟨rfl⟩
  intro m₀ hm₀
  obtain ⟨φ, hφ⟩ := exists_kpAmbientTest_compression_trace_ne_zero K 1 S hS V E hE m₀ ν hne
  exact ⟨φ, kpAmbientTest_ordinaryTrace K V E hE ν S hS h φ m₀ hφ⟩

end Ordinary
end Langlands.KazhdanPatterson
