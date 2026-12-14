import Langlands.Covering.KazhdanPatterson.KPLinearSphericalTest
import Langlands.TraceFormula.ArchimedeanCharacterKernels
import Langlands.TraceFormula.ArchimedeanUnitaryTraceClassReduction
import Langlands.Analysis.TraceClassIdealProof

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
set_option maxHeartbeats 6000000
set_option quotPrecheck false
set_option Elab.async false
variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  (S : CuspidalOperatorRealization K r) (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
local notation "P" => cuspidalRealizationClosure K r S

local notation "eGL" => GeneralLinearGroupPoints.adelicHomeomorph K (r + 1)
attribute [local instance] closureComplete sphericalComplete
open ArchimedeanUnitary ArchimedeanGL
theorem kpLinearArchAction_comm (a : InfiniteAdelicGL K (r+1)) (v : Global.FinitePlace K)
    (g : FiniteLocalGL K (r+1) v) :
    Commute (kpLinearArchAction S hS a) (kpLinearClosureAction S hS (kpLinearPlaceMap K r v g)) := by
  let d := FiniteAdelicGL.localInclusion K (r+1) v g
  have h : Commute (a, (1 : FiniteAdelicGL K (r+1))) ((1 : InfiniteAdelicGL K (r+1)), d) := by
    change (_, _) * (_, _) = (_, _) * (_, _)
    exact Prod.ext ((mul_one a).trans (one_mul a).symm) ((one_mul d).trans (mul_one d).symm)
  have hh : Commute ((eGL).symm (AdelicGL.ofInfinite K (r+1) a)) (kpLinearPlaceMap K r v g) := by
    rw [kpLinearPlaceMap_adelic]
    exact (h.map (AdelicGL.split K (r+1)).symm).map (eGL).symm
  exact hh.map (kpLinearClosureAction S hS)

theorem kpLinearArchAction_unitary : IsUnitaryRepresentation (kpLinearArchAction S hS) := by
  have hn : ∀ a x, ‖kpLinearArchAction S hS a x‖ = ‖x‖ := fun a => kpLinearClosureAction_norm S hS _
  refine ⟨continuous_prod_of_continuous_lipschitzWith' _ 1 ?_ ?_, fun a =>
    (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (kpLinearArchAction S hS a : P →ₗ[ℂ] P)).mp (hn a)⟩
  · intro a
    have hi : Isometry (kpLinearArchAction S hS a) := by
      apply Isometry.of_dist_eq
      intro x y
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, hn]
    exact hi.lipschitzWith
  · intro x
    exact ((continuous_canonicalL2RightAction_orbit hGL x.val).comp
      ((eGL).symm.continuous.comp (AdelicGL.ofInfinite K (r+1)).continuous)).subtype_mk _

variable [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (ν : Measure (InfiniteAdelicGL K (r+1))) [ν.IsHaarMeasure]

local notation "A" => integratedKernel ν (kpLinearArchAction S hS) (kpLinearArchAction_unitary S hS)
local notation "hA" => integratedKernel_isIntegratedOperator ν (kpLinearArchAction S hS)
  (kpLinearArchAction_unitary S hS)

theorem kpLinearArchKernel_comm (φ : SmoothCompactKernel K (r+1)) (v : Global.FinitePlace K)
    (g : FiniteLocalGL K (r+1) v) :
    Commute (A φ) (kpLinearClosureAction S hS (kpLinearPlaceMap K r v g)) := by
  symm
  exact ContinuousLinearMap.ext (map_integrated_apply ν (kpLinearArchAction_unitary S hS) hA hA
    (kpLinearClosureAction S hS (kpLinearPlaceMap K r v g))
    (fun a x => DFunLike.congr_fun (kpLinearArchAction_comm S hS a v g).symm.eq x) φ)

variable (V : Finset (Global.FinitePlace K))
local notation "Q" => kpLinearSphericalProjection S hS V

/-- Smooth correlation at infinity compressed to the joint spherical subspace. -/
def kpLinearArchSquare (φ : SmoothCompactKernel K (r+1)) : P →L[ℂ] P :=
  Q * A (correlation ν φ) * Q

theorem kpLinearArchSquare_eq (φ : SmoothCompactKernel K (r+1)) :
    kpLinearArchSquare S hS ν V φ = star (A φ * Q) * (A φ * Q) := by
  have hs : star Q = Q := isSelfAdjoint_starProjection _
  unfold kpLinearArchSquare
  rw [integrated_correlation ν (kpLinearArchAction_unitary S hS) hA, star_mul, hs]
  change Q * (star (A φ) * A φ) * Q = _
  simp only [mul_assoc]

theorem kpLinearArchSquare_comm (φ : SmoothCompactKernel K (r+1)) (v : Global.FinitePlace K)
    (hv : v ∈ V) (g : FiniteLocalGL K (r+1) v) :
    Commute (kpLinearArchSquare S hS ν V φ) (kpLinearClosureAction S hS (kpLinearPlaceMap K r v g)) := by
  have hQ : Commute Q (kpLinearClosureAction S hS (kpLinearPlaceMap K r v g)) :=
    kpLinearSphericalProjection_comm S hS V v hv g
  exact (hQ.mul_left (kpLinearArchKernel_comm S hS ν (correlation ν φ) v g)).mul_left hQ

variable (E : ∀ w : Global.FinitePlace K, FiniteCompletion K w ≃+* (NumberField.HeightOneSpectrum.adicAbv K w).Completion)
  (hE : ∀ w, Continuous (E w) ∧ Continuous (E w).symm)

local notation "G₀" => fun w : V => GeneralLinear (r + 1)
  (NumberField.HeightOneSpectrum.adicAbv K w.val).Completion
local notation "ι₀" => fun w : V => kpLinearTestPlace w.val (E w.val) r
local notation "hc₀" => fun w : V => kpLinearTestPlace_continuous S hS w.val (E w.val) (hE w.val)

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

open Langlands.HarmonicAnalysis
open scoped Classical
variable [∀ w : V, MeasurableSpace (GeneralLinear (r + 1) (NumberField.HeightOneSpectrum.adicAbv K w.val).Completion)]
  [∀ w : V, BorelSpace (GeneralLinear (r + 1) (NumberField.HeightOneSpectrum.adicAbv K w.val).Completion)]
  (m : ∀ w : V, Measure (GeneralLinear (r + 1) (NumberField.HeightOneSpectrum.adicAbv K w.val).Completion))
  [∀ w, (m w).IsHaarMeasure]

local notation "T" => kpLinearClosureTestProduct S hS V E hE m

theorem kpLinearArchSquare_traceClass (φ : SmoothCompactKernel K (r+1))
    (f : ∀ w, SchwartzBruhat ((G₀) w)) :
    IsTraceClass (T f ∘L kpLinearArchSquare S hS ν V φ) := by
  change IsTraceClass (T f * (Q * A (correlation ν φ) * Q))
  rw [mul_assoc Q, ← mul_assoc]
  exact isTraceClass_precomp _ _ (kpLinearSphericalTest_traceClass S hS V E hE m f)

/-- A nonzero spherical projection can be smoothed at infinity without losing
trace detection by the selected finite tests. -/
theorem exists_kpLinearArchSquare_trace_ne_zero (hne : Q ≠ 0) :
    ∃ φ : SmoothCompactKernel K (r+1), ∃ f, operatorTrace (T f ∘L kpLinearArchSquare S hS ν V φ) ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x, Q x ≠ 0 := by
    by_contra! h
    exact hne (ContinuousLinearMap.ext h)
  obtain ⟨φ, hφ⟩ := exists_integrated_ne_zero ν (kpLinearArchAction_unitary S hS) hA hx
  have hB : A φ * Q ≠ 0 := fun h => hφ (DFunLike.congr_fun h x)
  have hct (f : ∀ w, SchwartzBruhat ((G₀) w)) : IsTraceClass (T f ∘L (A φ * Q)) := by
    have ht : Commute (A φ) (T f) := kpFiniteTestProduct_comm (G := G₀) m (kpLinearClosureAction S hS)
      ι₀ (kpLinearClosureAction_norm S hS) hc₀ f (A φ) (fun p g =>
        (kpLinearArchKernel_comm S hS ν φ p.val (Matrix.GeneralLinearGroup.map (E p.val).symm.toRingHom g)).eq)
    change IsTraceClass (T f * (A φ * Q))
    rw [← mul_assoc, ht.symm.eq, mul_assoc]
    exact isTraceClass_postcomp _ _ (kpLinearSphericalTest_traceClass S hS V E hE m f)
  have hcomm (p q : V) (hpq : p ≠ q) (g : (G₀) p) (h : (G₀) q) :
      kpLinearClosureAction S hS ((ι₀) p g) ∘L kpLinearClosureAction S hS ((ι₀) q h) =
      kpLinearClosureAction S hS ((ι₀) q h) ∘L kpLinearClosureAction S hS ((ι₀) p g) :=
    ofPlace_act_comm (F := K) (G := GLG) (π := kpLinearClosureAction S hS)
      p.val q.val (fun he => hpq (Subtype.ext he))
      ((localGLEquiv K (r+1) (.inr p.val)).symm (Matrix.GeneralLinearGroup.map (E p.val).symm.toRingHom g))
      ((localGLEquiv K (r+1) (.inr q.val)).symm (Matrix.GeneralLinearGroup.map (E q.val).symm.toRingHom h))
  refine ⟨φ, ?_⟩
  rw [kpLinearArchSquare_eq]
  refine exists_kpFiniteTestProduct_trace_ne_zero (G := G₀) m (kpLinearClosureAction S hS)
    ι₀ (kpLinearClosureAction_norm S hS) hc₀ hcomm (A φ * Q) ?_ hB hct
  intro p g
  let d := Matrix.GeneralLinearGroup.map (E p.val).symm.toRingHom g
  have hQ : Commute Q (kpLinearClosureAction S hS (kpLinearPlaceMap K r p.val d)) :=
    kpLinearSphericalProjection_comm S hS V p.val p.property d
  exact ((kpLinearArchKernel_comm S hS ν φ p.val d).mul_left hQ).eq

end Langlands.KazhdanPatterson
