import Langlands.Endoscopy.GeometricTransfer.ArchChamber
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! # Finite sets of regular directions in each degree -/

noncomputable section
open Set TensorProduct
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer

namespace RayJet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A set of directions determining the homogeneous term for every function
at once, chosen separately in each degree. -/
theorem exists_samples {Ω : Set E} (ho : IsOpen Ω) (hne : Ω.Nonempty) (n : ℕ) :
    ∃ s : Finset Ω, ∀ f : E → ℂ, (∀ v ∈ s, homogeneous f n v.val = 0) →
      homogeneous f n = 0 := by
  classical
  let q : Ω → (⨂[ℝ] _ : Fin n, E) := fun v => PiTensorProduct.tprod ℝ (fun _ => v.val)
  obtain ⟨t, ht, _, hspan, _⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℝ (q '' univ)
  obtain ⟨s, _, hs, hst⟩ := t.finite_toSet.exists_subset_finite_image_eq ht
  refine ⟨hs.toFinset, fun f hf => homogeneous_zero ho hne n ?_⟩
  let L : (⨂[ℝ] _ : Fin n, E) →ₗ[ℝ] ℂ :=
    (n.factorial : ℝ)⁻¹ • PiTensorProduct.lift (iteratedFDeriv ℝ n f 0).toMultilinearMap
  have eval (v : Ω) : L (q v) = homogeneous f n v.val := by
    simp only [L, q, LinearMap.smul_apply, PiTensorProduct.lift.tprod, homogeneous]
    rfl
  have hker : Submodule.span ℝ (q '' univ) ≤ LinearMap.ker L := by
    rw [← hspan, ← hst, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    exact (eval v).trans (hf v (hs.mem_toFinset.mpr hv))
  intro x hx
  rw [← eval ⟨x, hx⟩]
  exact hker (Submodule.subset_span (mem_image_of_mem q (mem_univ _)))

end RayJet

namespace ArchOrbital.Chamber
open RayJet
universe u v w
variable {A : ArchOrbital.{u,v,w}} (C : A.Chamber) [FiniteDimensional ℝ C.E]

def samples (n : ℕ) : Finset C.Ω :=
  (exists_samples C.openSet C.nonempty n).choose

theorem samples_detect (x : A.Q) (n : ℕ)
    (h : ∀ v : C.samples n, (C.ray v.val).read n x = 0) :
    homogeneous (C.extend x) n = 0 := by
  apply (exists_samples C.openSet C.nonempty n).choose_spec
  intro v hv
  exact (C.read_ray x v n).symm.trans (h ⟨v, hv⟩)

variable {D : Type} (charts : D → A.Chamber) [∀ d, FiniteDimensional ℝ (charts d).E]
  {S : Set A.X} (over : ∀ d (v : (charts d).Ω), ((charts d).ray v).Over S)

abbrev SampleIndex := Σ n : ℕ, Σ d, (charts d).samples n

def sampled : A.Local S →L[ℂ] (SampleIndex charts → ℂ) :=
  ContinuousLinearMap.pi fun p =>
    ((charts p.2.1).ray p.2.2.val).localRead (over _ _) p.1

theorem sampled_zero (x : A.Q) :
    sampled charts over (A.localize S x) = 0 ↔
      ∀ d n, homogeneous ((charts d).extend x) n = 0 := by
  constructor
  · intro h d n
    exact (charts d).samples_detect x n fun v => congrFun h ⟨n, d, v⟩
  · intro h
    funext p
    exact ((charts p.2.1).read_ray x p.2.2.val p.1).trans
      (congrFun (h p.2.1 p.1) p.2.2.val.val)

variable [Finite D]

theorem countable_sampleIndex : Countable (SampleIndex charts) := by
  unfold SampleIndex
  infer_instance

def through (N : ℕ) : Finset (SampleIndex charts) := by
  classical
  letI := Fintype.ofFinite D
  exact (Finset.range (N + 1)).sigma fun n =>
    Finset.univ.sigma fun d => (charts d).samples n |>.attach

theorem through_detect (N : ℕ) (x : A.Q)
    (h : ∀ i ∈ through charts N, sampled charts over (A.localize S x) i = 0) :
    ∀ d n, n ≤ N → homogeneous ((charts d).extend x) n = 0 := by
  intro d n hn
  apply (charts d).samples_detect
  intro v
  exact h ⟨n, d, v⟩ (by simp [through, hn])

end ArchOrbital.Chamber
end Langlands.Endoscopy.GeometricTransfer
