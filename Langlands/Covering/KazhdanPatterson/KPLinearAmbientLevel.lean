import Langlands.Covering.KazhdanPatterson.KPLinearAmbientTest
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
theorem kpAmbientArchAction_comm (a : InfiniteAdelicGL K (r+1)) (v : Global.FinitePlace K)
    (g : FiniteLocalGL K (r+1) v) :
    Commute (kpAmbientArchAction K r a) (R (kpLinearPlaceMap K r v g)) := by
  let d := FiniteAdelicGL.localInclusion K (r+1) v g
  have h : Commute (a, (1 : FiniteAdelicGL K (r+1))) ((1 : InfiniteAdelicGL K (r+1)), d) := by
    change (_, _) * (_, _) = (_, _) * (_, _)
    exact Prod.ext ((mul_one a).trans (one_mul a).symm) ((one_mul d).trans (mul_one d).symm)
  have hh : Commute ((eGL).symm (AdelicGL.ofInfinite K (r+1) a)) (kpLinearPlaceMap K r v g) := by
    rw [kpLinearPlaceMap_adelic]
    exact (h.map (AdelicGL.split K (r+1)).symm).map (eGL).symm
  exact hh.map R

variable (V : Finset (Global.FinitePlace K))

private theorem place_comm_place (u v : Global.FinitePlace K) (huv : u ≠ v)
    (a : FiniteLocalGL K (r+1) u) (g : FiniteLocalGL K (r+1) v) :
    Commute (R (kpLinearPlaceMap K r u a))
      (R (kpLinearPlaceMap K r v g)) :=
  ofPlace_act_comm (F := K) (G := GLG) (π := R) u v huv
    ((localGLEquiv K (r+1) (.inr u)).symm a) ((localGLEquiv K (r+1) (.inr v)).symm g)

private theorem comm_preserves_fixed {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B : H →L[ℂ] H} (h : Commute A B) {x : H} (hx : A x = x) : A (B x) = B x :=
  (congrArg (fun T : H →L[ℂ] H => T x) h.eq).trans (congrArg B hx)

theorem kpAmbientSphericalSpace_map (v : Global.FinitePlace K) (hv : v ∈ V)
    (g : FiniteLocalGL K (r+1) v) (x : L₂) (hx : x ∈ kpAmbientSphericalSpace K r V) :
    R (kpLinearPlaceMap K r v g) x ∈ kpAmbientSphericalSpace K r V :=
  ⟨fun k => comm_preserves_fixed (kpAmbientArchAction_comm K r k.val v g) (hx.1 k),
    fun u hu a ha => comm_preserves_fixed
      (place_comm_place K r u v (fun h => hu (h.symm ▸ hv)) a g) (hx.2 u hu a ha)⟩

theorem kpAmbientSphericalProjection_comm (v : Global.FinitePlace K) (hv : v ∈ V)
    (g : FiniteLocalGL K (r+1) v) :
    kpAmbientSphericalProjection K r V ∘L R (kpLinearPlaceMap K r v g) =
      R (kpLinearPlaceMap K r v g) ∘L kpAmbientSphericalProjection K r V := by
  let π := (R).comp (kpLinearPlaceMap K r v)
  have hn : ∀ a x, ‖π a x‖ = ‖x‖ := fun a => norm_canonicalL2RightAction hGL _
  exact (comp_starProjection_of_adjoint (kpAmbientSphericalSpace K r V) (π g) (π g⁻¹)
    (inner_act_left hn g) (kpAmbientSphericalSpace_map K r V v hv g)
    (kpAmbientSphericalSpace_map K r V v hv g⁻¹)).symm

/-- The orthogonal projector to the fixed vectors for a finite adelic level. -/
def kpAmbientLevelProjection (U : OpenSubgroup (FiniteAdelicGL K (r+1))) : L₂ →L[ℂ] L₂ :=
  fixedProjection ((R).comp (((eGL).symm.toMonoidHom.comp
    (AdelicGL.ofFinite K (r+1))).comp U.toSubgroup.subtype))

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
local notation "Q" => kpAmbientSphericalProjection K r V

theorem kpAmbientTestProduct_comm_projection (f : ∀ w, SchwartzBruhat ((G₀) w)) :
    Commute Q (T f) :=
  kpFiniteTestProduct_comm (G := G₀) m R ι₀ hnR hcR f Q (fun p g =>
    kpAmbientSphericalProjection_comm K r V p.val p.property
      (Matrix.GeneralLinearGroup.map (E p.val).symm.toRingHom g))

open FiniteAdelicGL

theorem exists_kpAmbientTestProduct_level (f : ∀ w, SchwartzBruhat ((G₀) w)) :
    ∃ U : OpenSubgroup (FiniteAdelicGL K (r+1)), IsCompact (U : Set (FiniteAdelicGL K (r+1))) ∧
      kpAmbientLevelProjection K r U * (T f * Q) = T f * Q := by
  have hcomm (p q : V) (hpq : p ≠ q) (g : (G₀) p) (h : (G₀) q) :
      R ((ι₀) p g) ∘L R ((ι₀) q h) =
      R ((ι₀) q h) ∘L R ((ι₀) p g) :=
    ofPlace_act_comm (F := K) (G := GLG) (π := R)
      p.val q.val (fun he => hpq (Subtype.ext he))
      ((localGLEquiv K (r+1) (.inr p.val)).symm (Matrix.GeneralLinearGroup.map (E p.val).symm.toRingHom g))
      ((localGLEquiv K (r+1) (.inr q.val)).symm (Matrix.GeneralLinearGroup.map (E q.val).symm.toRingHom h))
  obtain ⟨U, hU⟩ := exists_kpFiniteTestProduct_level (G := G₀) m (R)
    ι₀ hnR hcR f hcomm
  let e (v : V) := generalLinearContinuousMulEquiv (E v.val) (hE v.val).1 (hE v.val).2 (r+1)
  let W (v : V) : OpenSubgroup (FiniteLocalGL K (r+1) v.val) :=
    (U v).comap (e v).toMonoidHom (e v).continuous
  let L := kpLinearJointLevel (r+1) V W
  have hL : L ≤ standardIntegral K (r+1) := inf_le_left
  refine ⟨L, (isCompact_standardIntegral K (r+1)).of_isClosed_subset L.isClosed hL, ?_⟩
  let ρ := (canonicalL2RightAction K GLG centralSplitTorusCharacter hGL).comp
    ((eGL).symm.toMonoidHom.comp (AdelicGL.ofFinite K (r+1)).toMonoidHom)
  apply ContinuousLinearMap.ext
  intro x
  let y := T f (Q x)
  have hloc (v : Global.FinitePlace K) (g : FiniteLocalGL K (r+1) v) :
      ρ (localInclusion K (r+1) v g) y = R (kpLinearPlaceMap K r v g) y := by
    rw [kpLinearPlaceMap_adelic]
    rfl
  apply fixedProjection_eq_self
  intro d
  refine kpLinearJointLevel_fixed (r+1) V W ρ y
    ((continuous_canonicalL2RightAction_orbit hGL y).comp
      ((eGL).symm.continuous.comp (AdelicGL.ofFinite K (r+1)).continuous)) ?_ ?_ d.val d.property
  · intro p g hg
    rw [hloc]
    have he : (ι₀) p (e p g) = kpLinearPlaceMap K r p.val g :=
      congrArg (kpLinearPlaceMap K r p.val) ((e p).symm_apply_apply g)
    rw [← he]
    exact DFunLike.congr_fun (hU p (e p g) hg) (Q x)
  · intro v hv g hg
    rw [hloc]
    exact comm_preserves_fixed (kpAmbientTestProduct_comm_outside K r V E hE m f v hv g)
      (kpAmbientSphericalProjection_outside K r V v hv g
        ((SetLike.ext_iff.mp (localIntegral_eq_sphericalSubgroup K v r) g).mp hg) x)

variable [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (ν : Measure (InfiniteAdelicGL K (r+1))) [ν.IsHaarMeasure]
local notation "A" => integratedKernel ν (kpAmbientArchAction K r) (kpAmbientArchAction_unitary K r)

theorem kpAmbientTest_eq (φ : SmoothCompactKernel K (r+1)) (f : ∀ w, SchwartzBruhat ((G₀) w)) :
    kpAmbientTest K r V E hE m ν φ f = Q * (A (correlation ν φ) * (T f * Q)) := by
  have ht (a : InfiniteAdelicGL K (r+1)) : Commute (kpAmbientArchAction K r a) (T f) :=
    kpFiniteTestProduct_comm (G := G₀) m R ι₀ hnR hcR f _ (fun p g =>
      (kpAmbientArchAction_comm K r a p.val (Matrix.GeneralLinearGroup.map (E p.val).symm.toRingHom g)).eq)
  have hA := integratedKernel_isIntegratedOperator ν _ (kpAmbientArchAction_unitary K r)
  have h : Commute (T f) (A (correlation ν φ)) :=
    ContinuousLinearMap.ext (map_integrated_apply ν (kpAmbientArchAction_unitary K r) hA hA (T f)
      (fun a x => DFunLike.congr_fun (ht a).symm.eq x) _)
  change T f * (Q * A (correlation ν φ) * Q) = _
  rw [← mul_assoc, ← mul_assoc, (kpAmbientTestProduct_comm_projection K r V E hE m f).symm.eq,
    mul_assoc Q, h.eq, mul_assoc Q, mul_assoc, (kpAmbientTestProduct_comm_projection K r V E hE m f).eq]

end Langlands.KazhdanPatterson
