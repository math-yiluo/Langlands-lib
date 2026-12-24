import Langlands.Analysis.FrechetCountableCover
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-! # Comparison with a countable family of Fréchet stages -/

noncomputable section
open Filter Set Topology
open scoped Uniformity
set_option autoImplicit false
namespace Langlands.Analysis
universe u v
variable {Y : Type v} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]

/-- Continuous linear maps from countably many Fréchet spaces covering a
complex space. The maps may have kernels. -/
structure FrechetStages (Y : Type v) [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] where
  E : ℕ → Type u
  [group : ∀ i, AddCommGroup (E i)]
  [real : ∀ i, Module ℝ (E i)]
  [complex : ∀ i, Module ℂ (E i)]
  [tower : ∀ i, IsScalarTower ℝ ℂ (E i)]
  [uniform : ∀ i, UniformSpace (E i)]
  [add : ∀ i, IsUniformAddGroup (E i)]
  [smul : ∀ i, ContinuousSMul ℝ (E i)]
  [convex : ∀ i, LocallyConvexSpace ℝ (E i)]
  [first : ∀ i, FirstCountableTopology (E i)]
  [complete : ∀ i, CompleteSpace (E i)]
  [hausdorff : ∀ i, T2Space (E i)]
  map : ∀ i, E i →L[ℂ] Y
  covers : ∀ y, ∃ i x, map i x = y

namespace FrechetStages
attribute [instance] group real complex tower uniform add smul convex first complete hausdorff
variable (B : FrechetStages.{u,v} Y) {X : Type*} [AddCommGroup X] [Module ℂ X]
  [Module ℝ X] [IsScalarTower ℝ ℂ X] (T : X →ₗ[ℂ] Y)

/-- Pairs with matching images in the ambient space. -/
def comparison (i : ℕ) : Submodule ℝ (X × B.E i) :=
  (LinearMap.ker ((T.comp (LinearMap.fst ℂ X (B.E i))) -
    (B.map i).toLinearMap.comp (LinearMap.snd ℂ X (B.E i)))).restrictScalars ℝ

theorem mem_comparison (i : ℕ) (z : X × B.E i) : z ∈ B.comparison T i ↔ T z.1 = B.map i z.2 :=
  sub_eq_zero

variable [UniformSpace X] [IsUniformAddGroup X] [FirstCountableTopology X] [CompleteSpace X]
  [T2Space X] [LocallyConvexSpace ℝ X] [ContinuousSMul ℝ X]

/-- Closed comparison graphs suffice for continuity, and a single stage then
represents the image of the whole source. -/
theorem continuous_of_closed (h : ∀ i, IsClosed {z : X × B.E i | T z.1 = B.map i z.2}) :
    Continuous T ∧ ∃ i, ∀ x, ∃ y, B.map i y = T x := by
  have hclosed (i : ℕ) : IsClosed (B.comparison T i : Set (X × B.E i)) := by
    convert h i using 1
    exact Set.ext (B.mem_comparison T i)
  have : ∀ i, CompleteSpace (B.comparison T i) := fun i =>
    (hclosed i).isComplete.completeSpace_coe
  have : ∀ i, IsUniformAddGroup (B.comparison T i) := fun i =>
    IsUniformAddGroup.comap (B.comparison T i).subtype
  have : ∀ i, FirstCountableTopology (B.comparison T i) := fun i =>
    (IsInducing.subtypeVal (t := (B.comparison T i : Set (X × B.E i)))).firstCountableTopology
  have : (𝓤 X).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero_swapped]
    infer_instance
  let q (i : ℕ) : B.comparison T i →L[ℝ] X :=
    (ContinuousLinearMap.fst ℝ X (B.E i)).comp (B.comparison T i).subtypeL
  have hcover : LinearCover q := by
    intro x
    obtain ⟨i, y, hy⟩ := B.covers (T x)
    exact ⟨i, ⟨(x, y), (B.mem_comparison T i _).mpr hy.symm⟩, rfl⟩
  obtain ⟨i, hi, ho⟩ := hcover.open_stage
  constructor
  · apply (ho.isQuotientMap (q i).continuous hi).continuous_iff.mpr
    have he : T ∘ q i = B.map i ∘ Prod.snd ∘ (Subtype.val : B.comparison T i → X × B.E i) := by
      funext z
      exact (B.mem_comparison T i z.val).mp z.property
    rw [he]
    exact (B.map i).continuous.comp (continuous_snd.comp continuous_subtype_val)
  · refine ⟨i, fun x => ?_⟩
    obtain ⟨z, rfl⟩ := hi x
    exact ⟨z.val.2, ((B.mem_comparison T i z.val).mp z.property).symm⟩

/-- Compare using any separating family of coordinates, assumed continuous
only after precomposition with the maps under comparison. -/
theorem continuous_of_coordinates {J : Type*} (e : J → Y → ℂ)
    (sep : ∀ y z, (∀ j, e j y = e j z) → y = z)
    (hT : ∀ j, Continuous (e j ∘ T)) (hB : ∀ i j, Continuous (e j ∘ B.map i)) :
    Continuous T ∧ ∃ i, ∀ x, ∃ y, B.map i y = T x := by
  apply B.continuous_of_closed T
  intro i
  have he : {z : X × B.E i | T z.1 = B.map i z.2} =
      ⋂ j, {z | e j (T z.1) = e j (B.map i z.2)} := by
    ext z
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h j => congrArg (e j) h, sep _ _⟩
  rw [he]
  exact isClosed_iInter fun j => isClosed_eq ((hT j).comp continuous_fst)
    ((hB i j).comp continuous_snd)

end FrechetStages
end Langlands.Analysis
