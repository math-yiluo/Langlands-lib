import Langlands.TraceFormula.ArchimedeanUnitaryTraceClassReduction
import Langlands.TraceFormula.IsotypicTrace.OccurrenceHilbertSum
import Langlands.TraceFormula.IsotypicTrace.RestrictAction
import Langlands.Analysis.TraceClassIdealProof
import Langlands.Representation.Unitary.FixedVectorOperatorAlgebra

/-! # Smooth archimedean tests at finite level -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.Archimedean
open Langlands.TraceFormula.ArchimedeanUnitary Langlands.TraceFormula.IsotypicTrace
open Langlands.UnitaryOccurrence
open scoped InnerProductSpace

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
  {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [MeasurableSpace (InfiniteAdelicGL K r)] [BorelSpace (InfiniteAdelicGL K r)]
  (m : Measure (InfiniteAdelicGL K r)) [m.IsHaarMeasure]
  (σ : InfiniteAdelicGL K r →* (E →L[ℂ] E)) (hσ : IsUnitaryRepresentation σ)
  (g : SmoothCompactKernel K r)

/-- Intertwining is preserved by integration against a smooth compact test. -/
theorem kpIntegratedKernel_intertwine (τ : InfiniteAdelicGL K r →* (F →L[ℂ] F))
    (hτ : IsUnitaryRepresentation τ) (J : E →L[ℂ] F) (hJ : ∀ a x, J (σ a x) = τ a (J x)) :
    J ∘L integratedKernel m σ hσ g = integratedKernel m τ hτ g ∘L J := by
  have hn : ∀ a x, ‖σ a x‖ = ‖x‖ := fun a =>
    (LinearMap.norm_map_iff_inner_map_map (σ a)).mpr (hσ.2 a)
  have hm : ∀ x, AEStronglyMeasurable (fun a => σ a x) m := by
    let : SecondCountableTopology (InfiniteAdelicGL K r) := infiniteGL_secondCountableTopology K r
    exact fun x => (hσ.1.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hg : Integrable g.val.val m :=
    (Langlands.Global.ArchimedeanGL.continuous K r g.val).integrable_of_hasCompactSupport g.property
  ext1 x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    integratedKernel_isIntegratedOperator m σ hσ g, integratedKernel_isIntegratedOperator m τ hτ g,
    ← J.integral_comp_comm (isometricActionIntegrand_integrable m σ hn hm _ hg x)]
  simp only [map_smul, hJ]

variable {G : Type} [Group G] (π : G →* (E →L[ℂ] E)) (U : Subgroup G)
  (hc : ∀ a b, Commute (σ a) (π b))

include hc in
theorem kpIntegratedKernel_commute (b : G) : Commute (integratedKernel m σ hσ g) (π b) :=
  (show Commute (π b) (integratedKernel m σ hσ g) from
    kpIntegratedKernel_intertwine m σ hσ g σ hσ (π b) fun a x =>
      DFunLike.congr_fun (hc a b).symm.eq x).symm

include hc in
omit [MeasurableSpace (InfiniteAdelicGL K r)] [BorelSpace (InfiniteAdelicGL K r)]
    [NumberField K] [CompleteSpace E] in
theorem kpLevel_invariant (a : InfiniteAdelicGL K r) :
    ∀ x ∈ fixedSpace π U, σ a x ∈ fixedSpace π U :=
  fun _ hx => mem_fixedSpace_of_commute (fun b => (hc a b).eq) hx

local notation "P" => fixedSpace π U
local notation "L" => integratedKernel m σ hσ g

/-- The archimedean representation on vectors of level `U`. -/
def kpLevelAction : InfiniteAdelicGL K r →* ((P) →L[ℂ] (P)) :=
  restrictAction σ (P) (kpLevel_invariant σ π U hc)

include hc in
theorem kpIntegratedKernel_projection : (P).starProjection ∘L L = L ∘L (P).starProjection :=
  kpIntegratedKernel_intertwine m σ hσ g σ hσ (P).starProjection fun a =>
    starProjection_commute σ hσ.2 (P) a (kpLevel_invariant σ π U hc a)
      (kpLevel_invariant σ π U hc a⁻¹)

include hc in
omit [MeasurableSpace (InfiniteAdelicGL K r)] [BorelSpace (InfiniteAdelicGL K r)]
    [NumberField K] [CompleteSpace E] in
theorem kpLevel_unitary (hu : IsUnitaryRepresentation σ) :
    IsUnitaryRepresentation (kpLevelAction σ π U hc) := by
  refine ⟨?_, restrictAction_inner σ (P) _ hu.2⟩
  exact (hu.1.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- Hilbert–Schmidt smoothing on the fixed vectors gives trace class after
precomposing the integrated kernel with the level projector. -/
theorem kpIntegratedKernel_level_traceClass
    (hs : ∀ f, IsHilbertSchmidt (integratedKernel m
      (kpLevelAction σ π U hc) (kpLevel_unitary σ π U hc hσ) f)) :
    IsTraceClass (L ∘L (P).starProjection) := by
  let τ := restrictAction σ (P) (kpLevel_invariant σ π U hc)
  have hu : IsUnitaryRepresentation τ := kpLevel_unitary σ π U hc hσ
  have hj := kpIntegratedKernel_intertwine m τ hu g σ hσ (P).subtypeL (fun _ _ => rfl)
  have ht := integratedKernel_isTraceClass_of_isHilbertSchmidt m τ hu hs g
  have h := isTraceClass_sandwich _ (P).subtypeL (P).orthogonalProjectionOnto ht
  rw [hj, ContinuousLinearMap.comp_assoc] at h
  exact h

/-- A finite test whose right level is `V`, composed with the archimedean
kernel and the outside projection, is trace class given Hilbert–Schmidt
smoothing at the finer level. -/
theorem kpIntegratedKernel_product_traceClass (V : Subgroup G) (B : E →L[ℂ] E)
    (hB : (B ∘L (P).starProjection) ∘L (fixedSpace π V).starProjection = B ∘L (P).starProjection)
    (hs : ∀ f, IsHilbertSchmidt (integratedKernel m
      (kpLevelAction σ π V hc) (kpLevel_unitary σ π V hc hσ) f)) :
    IsTraceClass (B ∘L (L ∘L (P).starProjection)) := by
  have ht := isTraceClass_postcomp _ (B ∘L (P).starProjection)
    (kpIntegratedKernel_level_traceClass m σ hσ g π V hc hs)
  rw [← kpIntegratedKernel_projection m σ hσ g π V hc, ← ContinuousLinearMap.comp_assoc, hB,
    ContinuousLinearMap.comp_assoc, kpIntegratedKernel_projection m σ hσ g π U hc] at ht
  exact ht

/-- The output-level variant uses left invariance of the finite tests. -/
theorem kpIntegratedKernel_output_traceClass (V : Subgroup G) (B : E →L[ℂ] E)
    (hB : ∀ a, Commute B (σ a))
    (hV : ∀ x, B ((P).starProjection x) ∈ fixedSpace π V)
    (hs : ∀ f, IsHilbertSchmidt (integratedKernel m
      (kpLevelAction σ π V hc) (kpLevel_unitary σ π V hc hσ) f)) :
    IsTraceClass (B ∘L (L ∘L (P).starProjection)) := by
  have hL : B ∘L L = L ∘L B := kpIntegratedKernel_intertwine m σ hσ g σ hσ B
    (fun a x => DFunLike.congr_fun (hB a).eq x)
  have he : (fixedSpace π V).starProjection ∘L (B ∘L (P).starProjection) = B ∘L (P).starProjection :=
    ContinuousLinearMap.ext fun x => Submodule.starProjection_eq_self_iff.mpr (hV x)
  have ht := isTraceClass_precomp _ (B ∘L (P).starProjection)
    (kpIntegratedKernel_level_traceClass m σ hσ g π V hc hs)
  rw [ContinuousLinearMap.comp_assoc, he, ← ContinuousLinearMap.comp_assoc, ← hL,
    ContinuousLinearMap.comp_assoc] at ht
  exact ht

end Langlands.KazhdanPatterson
