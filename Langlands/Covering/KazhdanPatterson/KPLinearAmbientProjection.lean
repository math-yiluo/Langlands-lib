import Langlands.Covering.KazhdanPatterson.KPLinearArchSquare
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
set_option maxHeartbeats 950000
set_option quotPrecheck false
set_option Elab.async false
variable (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (r : ℕ)
  (S : CuspidalOperatorRealization K r) (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
local notation "P" => cuspidalRealizationClosure K r S

local notation "eGL" => GeneralLinearGroupPoints.adelicHomeomorph K (r + 1)

attribute [local instance] closureComplete sphericalComplete
local notation "L₂" => Lp ℂ 2 (canonicalMeasure K GLG)
local notation "R" => canonicalL2BoundedRightAction hGL
local notation "aInf" => (eGL).symm.toMonoidHom.comp (AdelicGL.ofInfinite K (r+1))

/-- Archimedean translations on the full canonical quotient. -/
def kpAmbientArchAction : InfiniteAdelicGL K (r+1) →* (L₂ →L[ℂ] L₂) :=
  (R).comp aInf


variable (V : Finset (Global.FinitePlace K))

/-- Fixed vectors at the standard infinite compact and at every finite place outside `V`. -/
def kpAmbientSphericalSpace : Submodule ℂ L₂ where
  carrier := {x | (∀ k : standardInfiniteCompact K (r+1), kpAmbientArchAction K r k.val x = x) ∧
    ∀ v ∉ V, ∀ g ∈ sphericalSubgroup (padicField v) r,
      R (kpLinearPlaceMap K r v g) x = x}
  zero_mem' := ⟨fun _ => map_zero _, fun _ _ _ _ => map_zero _⟩
  add_mem' hx hy := ⟨fun k => (map_add _ _ _).trans (congrArg₂ (· + ·) (hx.1 k) (hy.1 k)),
    fun v hv g hg => (map_add _ _ _).trans (congrArg₂ (· + ·) (hx.2 v hv g hg) (hy.2 v hv g hg))⟩
  smul_mem' c _ hx := ⟨fun k => (map_smul _ _ _).trans (congrArg (c • ·) (hx.1 k)),
    fun v hv g hg => (map_smul _ _ _).trans (congrArg (c • ·) (hx.2 v hv g hg))⟩

local instance ambientSphericalComplete : CompleteSpace (kpAmbientSphericalSpace K r V) := by
  have h : IsClosed (kpAmbientSphericalSpace K r V : Set L₂) := by
    change IsClosed ({x : L₂ | ∀ k : standardInfiniteCompact K (r+1), kpAmbientArchAction K r k.val x = x} ∩
      {x : L₂ | ∀ v ∉ V, ∀ g ∈ sphericalSubgroup (padicField v) r,
        R (kpLinearPlaceMap K r v g) x = x})
    simp only [Set.ofPred_forall]
    apply IsClosed.inter
    · exact isClosed_iInter fun k => isClosed_eq (kpAmbientArchAction K r k.val).continuous continuous_id
    · exact isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_iInter fun g => isClosed_iInter fun _ =>
          isClosed_eq (R (kpLinearPlaceMap K r v g)).continuous continuous_id
  exact h.completeSpace_coe

/-- Orthogonal projection to the simultaneous spherical space. -/
def kpAmbientSphericalProjection : L₂ →L[ℂ] L₂ := (kpAmbientSphericalSpace K r V).starProjection

omit [CompactSpace (AdeleQuotient K)] in
theorem kpAmbientSphericalProjection_outside (v : Global.FinitePlace K) (hv : v ∉ V)
    (g) (hg : g ∈ sphericalSubgroup (padicField v) r) (x : L₂) :
    R (kpLinearPlaceMap K r v g) (kpAmbientSphericalProjection K r V x) =
      kpAmbientSphericalProjection K r V x :=
  ((kpAmbientSphericalSpace K r V).starProjection_apply_mem x).2 v hv g hg

private theorem closure_project_fixed (a : AdelicGroupPoints K GLG) (y : L₂) (hy : R a y = y) :
    kpLinearClosureAction S hS a ((P).orthogonalProjectionOnto y) = (P).orthogonalProjectionOnto y := by
  have hn : ∀ a x, ‖R a x‖ = ‖x‖ := norm_canonicalL2RightAction hGL
  have hi (g : AdelicGroupPoints K GLG) (x : L₂) (hx : x ∈ P) : R g x ∈ P :=
    (kpLinearClosureAction S hS g ⟨x, hx⟩).property
  have hc := comp_starProjection_of_adjoint P (R a) (R a⁻¹) (inner_act_left hn a) (hi a) (hi a⁻¹)
  apply Subtype.ext
  exact (DFunLike.congr_fun hc y).trans (congrArg (P).starProjection hy)

private theorem starProjection_restrict {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U W : Submodule ℂ H) [U.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    (D : Submodule ℂ U) [D.HasOrthogonalProjection]
    (hi : ∀ z ∈ D, z.val ∈ W) (hp : ∀ y ∈ W, U.orthogonalProjectionOnto y ∈ D) (x : U) :
    W.starProjection x.val = (D.starProjection x).val := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hi _ (D.starProjection_apply_mem x)) ?_
  intro y hy
  have he := Submodule.starProjection_inner_eq_zero x (U.orthogonalProjectionOnto y) (hp y hy)
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at he
  exact he

/-- The ambient spherical projection acts on each cuspidal closure by its own
spherical projection. -/
theorem kpAmbientSphericalProjection_subtype (x : P) :
    kpAmbientSphericalProjection K r V x.val = (kpLinearSphericalProjection S hS V x).val := by
  refine starProjection_restrict P (kpAmbientSphericalSpace K r V) (kpLinearSphericalSpace S hS V) ?_ ?_ x
  · intro z hz
    exact ⟨fun k => congrArg (fun t : P => t.val) (hz.1 k),
      fun v hv g hg => congrArg (fun t : P => t.val) (hz.2 v hv g hg)⟩
  · intro y hy
    constructor
    · intro k
      have hk : kpAmbientArchAction K r k.val y = y := hy.1 k
      unfold kpLinearArchAction
      unfold kpAmbientArchAction at hk
      rw [MonoidHom.comp_apply] at hk ⊢
      exact closure_project_fixed K r S hS _ y hk
    · intro v hv g hg
      exact closure_project_fixed K r S hS (kpLinearPlaceMap K r v g) y (hy.2 v hv g hg)

open ArchimedeanUnitary ArchimedeanGL

omit [CompactSpace (AdeleQuotient K)] in
theorem kpAmbientArchAction_unitary : IsUnitaryRepresentation (kpAmbientArchAction K r) := by
  have hn : ∀ a x, ‖kpAmbientArchAction K r a x‖ = ‖x‖ := fun a => norm_canonicalL2RightAction hGL _
  refine ⟨continuous_prod_of_continuous_lipschitzWith' _ 1 ?_ ?_, fun a =>
    (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (kpAmbientArchAction K r a : L₂ →ₗ[ℂ] L₂)).mp (hn a)⟩
  · intro a
    have hi : Isometry (kpAmbientArchAction K r a) := by
      apply Isometry.of_dist_eq
      intro x y
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, hn]
    exact hi.lipschitzWith
  · intro x
    exact ((continuous_canonicalL2RightAction_orbit hGL x).comp
      ((eGL).symm.continuous.comp (AdelicGL.ofInfinite K (r+1)).continuous))

variable [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (ν : Measure (InfiniteAdelicGL K (r+1))) [ν.IsHaarMeasure]

/-- The compressed correlation on the full canonical quotient. -/
def kpAmbientArchSquare (φ : SmoothCompactKernel K (r+1)) : L₂ →L[ℂ] L₂ :=
  kpAmbientSphericalProjection K r V *
    integratedKernel ν (kpAmbientArchAction K r) (kpAmbientArchAction_unitary K r) (correlation ν φ) *
    kpAmbientSphericalProjection K r V

theorem kpAmbientArchSquare_subtype (φ : SmoothCompactKernel K (r+1)) (x : P) :
    kpAmbientArchSquare K r V ν φ x.val = (kpLinearArchSquare S hS ν V φ x).val := by
  have h (ψ : SmoothCompactKernel K (r+1)) (z : P) :
      integratedKernel ν (kpAmbientArchAction K r) (kpAmbientArchAction_unitary K r) ψ z.val =
      (integratedKernel ν (kpLinearArchAction S hS) (kpLinearArchAction_unitary S hS) ψ z).val :=
    (map_integrated_apply ν (kpLinearArchAction_unitary S hS)
      (integratedKernel_isIntegratedOperator ν _ (kpLinearArchAction_unitary S hS))
      (integratedKernel_isIntegratedOperator ν _ (kpAmbientArchAction_unitary K r)) (P).subtypeL
      (fun _ _ => rfl) ψ z).symm
  unfold kpAmbientArchSquare kpLinearArchSquare
  simp only [mul_apply_eq_comp, kpAmbientSphericalProjection_subtype K r S hS V, h]

end Langlands.KazhdanPatterson
