import Langlands.Endoscopy.GeometricTransfer.ArchTestFamily
import Mathlib.Topology.Metrizable.ContinuousMap

/-! # Compact-open coordinates for fixed support stages -/

noncomputable section
open Langlands.Archimedean TopologicalSpace
open scoped Topology Manifold ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchTest

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {B : Type*} [TopologicalSpace B] {p : G → B}

local notation "𝔤" => GroupLieAlgebra I G

/-- A word derivative as a continuous function on the whole group. -/
def globalWord (w : List 𝔤) : smoothFunctions (G := G) I →ₗ[ℂ] C(G, ℂ) where
  toFun f := ⟨word I w f, (show ContMDiff I 𝓘(ℝ, ℂ) ∞ (word I w f : G → ℂ)
    from (word I w f).property).continuous⟩
  map_add' f g := by ext x; simp only [map_add]; rfl
  map_smul' c f := by ext x; simp only [map_smul]; rfl

theorem globalWord_expand {ι : Type*} (b : Module.Basis ι ℝ 𝔤) (w v : List 𝔤)
    (X : 𝔤) (f : smoothFunctions (G := G) I) :
    globalWord I (w ++ X :: v) f = ∑ i ∈ (b.repr X).support, (b.repr X i) •
      globalWord I (w ++ b i :: v) f := by
  let D : 𝔤 →ₗ[ℝ] smoothFunctions (G := G) I := {
    toFun Y := direction I Y (word I v f)
    map_add' Y Z := by
      apply Subtype.ext
      funext x
      exact map_add (mfderiv I 𝓘(ℝ, ℂ) (fun y => (word I v f).val (x⁻¹ * y)⁻¹) 1) Y Z
    map_smul' c Y := by
      apply Subtype.ext
      funext x
      exact map_smul (mfderiv I 𝓘(ℝ, ℂ) (fun y => (word I v f).val (x⁻¹ * y)⁻¹) 1) c Y }
  let L := ((globalWord I w).restrictScalars ℝ).comp D
  have hL (Y : 𝔤) : L Y = globalWord I (w ++ Y :: v) f := by
    ext x
    change (word I w (word I (Y :: v) f)).val x = (word I (w ++ Y :: v) f).val x
    rw [word_append]
  have h := congrArg L (b.linearCombination_repr X)
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul] at h
  simp only [hL] at h
  exact h.symm

theorem continuous_globalWord {ι : Type*} (b : Module.Basis ι ℝ 𝔤)
    {X : Type*} [TopologicalSpace X] (f : X → smoothFunctions (G := G) I)
    (h : ∀ w : List ι, Continuous fun x => globalWord I (w.map b) (f x)) (w : List 𝔤) :
    Continuous fun x => globalWord I w (f x) := by
  suffices ∀ v : List ι, Continuous fun x => globalWord I (v.map b ++ w) (f x) by
    simpa using this []
  induction w with
  | nil => simpa using h
  | cons Y w ih =>
    intro v
    simp_rw [globalWord_expand I b (v.map b) w Y]
    apply continuous_finsetSum
    intro i _
    have hvi : Continuous fun x => globalWord I (v.map b ++ b i :: w) (f x) := by
      simpa using ih (v ++ [i])
    exact hvi.const_smul (b.repr Y i)

namespace Space
variable {I} (V : Space I G p) (K : Compacts B)

/-- All word derivatives of tests on a fixed support stage. -/
def coordinates : V.stage K →ₗ[ℂ] (List 𝔤 → C(G, ℂ)) :=
  LinearMap.pi fun w => (globalWord I w).comp (V.smoothMap.comp (V.stage K).subtype)

theorem coordinates_injective : Function.Injective (V.coordinates K) := by
  intro f g e
  apply Subtype.ext
  apply Subtype.ext
  funext x
  exact congrArg (fun q : List 𝔤 → C(G, ℂ) => q [] x) e

theorem continuous_coordinates : Continuous[V.stageTopology K, _] (V.coordinates K) := by
  let _ := V.stageTopology K
  have hd : Continuous (V.derivatives.comp (V.stage K).subtype) := continuous_induced_dom
  apply continuous_pi
  intro w
  rw [continuous_iff_continuousAt]
  intro f
  refine (ContinuousMap.tendsto_compactOpen_iff_forall _ _).mpr ?_
  intro L hL
  exact ((continuous_apply (⟨L, hL⟩ : Compacts G)).comp
    ((continuous_apply w).comp hd)).continuousAt

theorem stageTopology_eq :
    V.stageTopology K = induced (V.coordinates K) inferInstance := by
  apply le_antisymm (continuous_iff_le_induced.mp (V.continuous_coordinates K))
  let t := induced (V.coordinates K) inferInstance
  let _ : TopologicalSpace (V.stage K) := t
  have h : Continuous (V.coordinates K) := continuous_induced_dom
  apply continuous_iff_le_induced.mp
  exact continuous_pi fun w => continuous_pi fun L =>
    (ContinuousMap.continuous_restrict (L : Set G)).comp ((continuous_apply w).comp h)

theorem stageTopology_basis {ι : Type*} (b : Module.Basis ι ℝ 𝔤) :
    V.stageTopology K = induced (fun f : V.stage K => fun w : List ι =>
      V.coordinates K f (w.map b)) inferInstance := by
  let q := fun f : V.stage K => fun w : List ι => V.coordinates K f (w.map b)
  apply le_antisymm
  · let _ := V.stageTopology K
    exact continuous_iff_le_induced.mp (continuous_pi fun w =>
      (continuous_apply (w.map b)).comp (V.continuous_coordinates K))
  · rw [V.stageTopology_eq]
    let _ : TopologicalSpace (V.stage K) := induced q inferInstance
    have h : Continuous q := continuous_induced_dom
    exact continuous_iff_le_induced.mp (continuous_pi (continuous_globalWord I b
      (fun f : V.stage K => V.smoothMap f.val) (fun w => (continuous_apply w).comp h)))

theorem stage_firstCountable [FiniteDimensional ℝ E] [WeaklyLocallyCompactSpace G]
    [SigmaCompactSpace G] : @FirstCountableTopology (V.stage K) (V.stageTopology K) := by
  rw [V.stageTopology_basis K (Module.finBasis ℝ 𝔤)]
  exact firstCountableTopology_induced _ _ _

theorem stage_hausdorff : @T2Space (V.stage K) (V.stageTopology K) := by
  let _ := V.stageTopology K
  exact T2Space.of_injective_continuous (V.coordinates_injective K) (V.continuous_coordinates K)

@[instance_reducible] def stageUniform : UniformSpace (V.stage K) :=
  UniformSpace.comap (V.derivatives.comp (V.stage K).subtype) inferInstance

theorem stage_add : @IsUniformAddGroup (V.stage K) (V.stageUniform K) _ :=
  IsUniformAddGroup.comap (V.derivatives.comp (V.stage K).subtype)

theorem stage_smul : @ContinuousSMul ℝ (V.stage K) _ _ (V.stageTopology K) :=
  continuousSMul_induced ((V.derivatives.comp (V.stage K).subtype).restrictScalars ℝ)

theorem stage_convex : @LocallyConvexSpace ℝ (V.stage K) _ _ _ _ (V.stageTopology K) :=
  LocallyConvexSpace.induced ((V.derivatives.comp (V.stage K).subtype).restrictScalars ℝ)

end Space
end Langlands.Endoscopy.GeometricTransfer.ArchTest
