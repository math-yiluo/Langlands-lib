import Langlands.Covering.KazhdanPatterson.KPLinearSphericalVector
import Langlands.Covering.KazhdanPatterson.KPFiniteTestDetection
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
set_option maxHeartbeats 2000000
set_option quotPrecheck false
set_option Elab.async false
variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  (S : CuspidalOperatorRealization K r) (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
local notation "P" => cuspidalRealizationClosure K r S

local notation "eGL" => GeneralLinearGroupPoints.adelicHomeomorph K (r + 1)

attribute [local instance] closureComplete
variable (V : Finset (Global.FinitePlace K))

/-- Fixed vectors at the standard infinite compact and at every finite place outside `V`. -/
def kpLinearSphericalSpace : Submodule ℂ P where
  carrier := {x | (∀ k : standardInfiniteCompact K (r+1), kpLinearArchAction S hS k.val x = x) ∧
    ∀ v ∉ V, ∀ g ∈ sphericalSubgroup (padicField v) r,
      kpLinearClosureAction S hS (kpLinearPlaceMap K r v g) x = x}
  zero_mem' := ⟨fun _ => map_zero _, fun _ _ _ _ => map_zero _⟩
  add_mem' hx hy := ⟨fun k => (map_add _ _ _).trans (congrArg₂ (· + ·) (hx.1 k) (hy.1 k)),
    fun v hv g hg => (map_add _ _ _).trans (congrArg₂ (· + ·) (hx.2 v hv g hg) (hy.2 v hv g hg))⟩
  smul_mem' c _ hx := ⟨fun k => (map_smul _ _ _).trans (congrArg (c • ·) (hx.1 k)),
    fun v hv g hg => (map_smul _ _ _).trans (congrArg (c • ·) (hx.2 v hv g hg))⟩

local instance sphericalComplete : CompleteSpace (kpLinearSphericalSpace S hS V) := by
  have h : IsClosed (kpLinearSphericalSpace S hS V : Set P) := by
    change IsClosed ({x : P | ∀ k : standardInfiniteCompact K (r+1), kpLinearArchAction S hS k.val x = x} ∩
      {x : P | ∀ v ∉ V, ∀ g ∈ sphericalSubgroup (padicField v) r,
        kpLinearClosureAction S hS (kpLinearPlaceMap K r v g) x = x})
    simp only [Set.ofPred_forall]
    apply IsClosed.inter
    · exact isClosed_iInter fun k => isClosed_eq (kpLinearArchAction S hS k.val).continuous continuous_id
    · exact isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_iInter fun g => isClosed_iInter fun _ =>
          isClosed_eq (kpLinearClosureAction S hS (kpLinearPlaceMap K r v g)).continuous continuous_id
  exact h.completeSpace_coe

/-- Orthogonal projection to the simultaneous spherical space. -/
def kpLinearSphericalProjection : P →L[ℂ] P := (kpLinearSphericalSpace S hS V).starProjection

theorem kpLinearSphericalProjection_outside (v : Global.FinitePlace K) (hv : v ∉ V)
    (g) (hg : g ∈ sphericalSubgroup (padicField v) r) (x : P) :
    kpLinearClosureAction S hS (kpLinearPlaceMap K r v g) (kpLinearSphericalProjection S hS V x) =
      kpLinearSphericalProjection S hS V x :=
  ((kpLinearSphericalSpace S hS V).starProjection_apply_mem x).2 v hv g hg

theorem kpLinearSphericalProjection_eventually_ne_zero (hs : IsCuspidalRealizationSphericalAtInfinity S) :
    ∃ V₀ : Finset (Global.FinitePlace K), ∀ V, V₀ ⊆ V → kpLinearSphericalProjection S hS V ≠ 0 := by
  obtain ⟨V₀, x, hx, hi, hf⟩ := exists_kpLinearSphericalVector S hS hs
  refine ⟨V₀, fun V hV h => hx ?_⟩
  have hm : x ∈ kpLinearSphericalSpace S hS V :=
    ⟨hi, fun v hv => hf v (fun hv' => hv (hV hv'))⟩
  have he : kpLinearSphericalProjection S hS V x = x := Submodule.starProjection_eq_self_iff.mpr hm
  exact he.symm.trans (congrArg (fun T : P →L[ℂ] P => T x) h)

private theorem arch_comm_place (a : InfiniteAdelicGL K (r+1)) (v : Global.FinitePlace K)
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

private theorem place_comm_place (u v : Global.FinitePlace K) (huv : u ≠ v)
    (a : FiniteLocalGL K (r+1) u) (g : FiniteLocalGL K (r+1) v) :
    Commute (kpLinearClosureAction S hS (kpLinearPlaceMap K r u a))
      (kpLinearClosureAction S hS (kpLinearPlaceMap K r v g)) :=
  ofPlace_act_comm (F := K) (G := GLG) (π := kpLinearClosureAction S hS) u v huv
    ((localGLEquiv K (r+1) (.inr u)).symm a) ((localGLEquiv K (r+1) (.inr v)).symm g)

private theorem comm_preserves_fixed {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B : H →L[ℂ] H} (h : Commute A B) {x : H} (hx : A x = x) : A (B x) = B x :=
  (congrArg (fun T : H →L[ℂ] H => T x) h.eq).trans (congrArg B hx)

theorem kpLinearSphericalSpace_map (v : Global.FinitePlace K) (hv : v ∈ V)
    (g : FiniteLocalGL K (r+1) v) (x : P) (hx : x ∈ kpLinearSphericalSpace S hS V) :
    kpLinearClosureAction S hS (kpLinearPlaceMap K r v g) x ∈ kpLinearSphericalSpace S hS V :=
  ⟨fun k => comm_preserves_fixed (arch_comm_place S hS k.val v g) (hx.1 k),
    fun u hu a ha => comm_preserves_fixed
      (place_comm_place S hS u v (fun h => hu (h.symm ▸ hv)) a g) (hx.2 u hu a ha)⟩

theorem kpLinearSphericalProjection_comm (v : Global.FinitePlace K) (hv : v ∈ V)
    (g : FiniteLocalGL K (r+1) v) :
    kpLinearSphericalProjection S hS V ∘L kpLinearClosureAction S hS (kpLinearPlaceMap K r v g) =
      kpLinearClosureAction S hS (kpLinearPlaceMap K r v g) ∘L kpLinearSphericalProjection S hS V := by
  let π := (kpLinearClosureAction S hS).comp (kpLinearPlaceMap K r v)
  have hn : ∀ a x, ‖π a x‖ = ‖x‖ := fun a => kpLinearClosureAction_norm S hS _
  exact (comp_starProjection_of_adjoint (kpLinearSphericalSpace S hS V) (π g) (π g⁻¹)
    (inner_act_left hn g) (kpLinearSphericalSpace_map S hS V v hv g)
    (kpLinearSphericalSpace_map S hS V v hv g⁻¹)).symm

theorem kpLinearSphericalProjection_square :
    star (kpLinearSphericalProjection S hS V) * kpLinearSphericalProjection S hS V =
    kpLinearSphericalProjection S hS V := by
  unfold kpLinearSphericalProjection
  rw [isSelfAdjoint_starProjection]
  exact ContinuousLinearMap.ext fun x => Submodule.starProjection_eq_self_iff.mpr
    ((kpLinearSphericalSpace S hS V).starProjection_apply_mem x)

open Langlands.HarmonicAnalysis

variable
  (E : ∀ w : Global.FinitePlace K, FiniteCompletion K w ≃+* (NumberField.HeightOneSpectrum.adicAbv K w).Completion)
  (hE : ∀ w, Continuous (E w) ∧ Continuous (E w).symm)

local notation "G₀" => fun w : V => GeneralLinear (r + 1)
  (NumberField.HeightOneSpectrum.adicAbv K w.val).Completion
local notation "ι₀" => fun w : V => kpLinearTestPlace w.val (E w.val) r
local notation "hc₀" => fun w : V => kpLinearTestPlace_continuous S hS w.val (E w.val) (hE w.val)

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

open scoped Classical
variable [∀ w : V, MeasurableSpace (GeneralLinear (r + 1) (NumberField.HeightOneSpectrum.adicAbv K w.val).Completion)]
  [∀ w : V, BorelSpace (GeneralLinear (r + 1) (NumberField.HeightOneSpectrum.adicAbv K w.val).Completion)]
  (m : ∀ w : V, Measure (GeneralLinear (r + 1) (NumberField.HeightOneSpectrum.adicAbv K w.val).Completion))
  [∀ w, (m w).IsHaarMeasure]


/-- A nonzero projection gives nonvanishing after a suitable tuple of tests,
provided finite tests make it trace class. -/
theorem exists_kpLinearSphericalProjection_trace_ne_zero
    (hne : kpLinearSphericalProjection S hS V ≠ 0)
    (ht : ∀ f, IsTraceClass (kpLinearClosureTestProduct S hS V E hE m f ∘L
      kpLinearSphericalProjection S hS V)) :
    ∃ f, operatorTrace (kpLinearClosureTestProduct S hS V E hE m f ∘L
      kpLinearSphericalProjection S hS V) ≠ 0 := by
  have hcomm (p q : V) (hpq : p ≠ q) (g : (G₀) p) (h : (G₀) q) :
      kpLinearClosureAction S hS ((ι₀) p g) ∘L kpLinearClosureAction S hS ((ι₀) q h) =
      kpLinearClosureAction S hS ((ι₀) q h) ∘L kpLinearClosureAction S hS ((ι₀) p g) :=
    (place_comm_place S hS p.val q.val (fun he => hpq (Subtype.ext he))
      (Matrix.GeneralLinearGroup.map (E p.val).symm.toRingHom g)
      (Matrix.GeneralLinearGroup.map (E q.val).symm.toRingHom h)).eq
  obtain ⟨f, hf⟩ := exists_kpFiniteTestProduct_trace_ne_zero (G := G₀) m (kpLinearClosureAction S hS)
    ι₀ (kpLinearClosureAction_norm S hS) hc₀ hcomm (kpLinearSphericalProjection S hS V)
    (fun p g => kpLinearSphericalProjection_comm S hS V p.val p.property
      (Matrix.GeneralLinearGroup.map (E p.val).symm.toRingHom g)) hne ht
  rw [kpLinearSphericalProjection_square] at hf
  exact ⟨f, hf⟩

end Langlands.KazhdanPatterson
