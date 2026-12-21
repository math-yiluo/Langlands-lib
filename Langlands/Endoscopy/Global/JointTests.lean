import Langlands.Endoscopy.Global.LocalTests
import Langlands.Representation.Tensor.ProductFunctionals
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-! # Joint smooth tests at infinity -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct
open Langlands.GroupScheme Langlands.Global Langlands.Stabilization.Geometric Langlands.FiniteTensor

namespace Langlands.Endoscopy.Global

open LocalTestData

section Compact

variable {J : Type} [Fintype J] {H : J → Type} [∀ i, Group (H i)]

/-- Finite dimensionality for translates of a product follows by mapping the tensor
product of the individual finite dimensional spaces into functions. -/
theorem biFinite_product (K : ∀ i, Subgroup (H i)) (f : ∀ i, H i → ℂ)
    (h : ∀ i, f i ∈ biFinite (K i)) :
    (fun x : ∀ i, H i => ∏ i, f i (x i)) ∈ biFinite (Subgroup.pi Set.univ K) := by
  change ∀ i, ∃ W : Submodule ℂ (H i → ℂ), FiniteDimensional ℂ W ∧
    ∀ a b : K i, (fun x => f i (a.val * x * b.val)) ∈ W at h
  choose W hW hw using h
  let T : (⨂[ℂ] i, W i) →ₗ[ℂ] ((∀ i, H i) → ℂ) := LinearMap.pi fun x =>
    productFunctional fun i => (LinearMap.proj (x i)).comp (W i).subtype
  refine ⟨T.range, inferInstance, ?_⟩
  intro a b
  let g : ∀ i, W i := fun i =>
    ⟨_, hw i ⟨a.val i, a.property i (Set.mem_univ i)⟩ ⟨b.val i, b.property i (Set.mem_univ i)⟩⟩
  refine ⟨PiTensorProduct.tprod ℂ g, ?_⟩
  funext x
  exact productFunctional_tprod (fun i => (LinearMap.proj (x i)).comp (W i).subtype) g

end Compact

variable {F : Type} [Field F] [NumberField F]

/-- One local datum for each infinite place. -/
abbrev InfiniteData (F : Type) [Field F] [NumberField F] :=
  ∀ w : NumberField.InfinitePlace F, LocalTestData (Sum.inl w : Place F)

namespace InfiniteData

attribute [local instance] Component.pointTopology

variable (A : InfiniteData F)

abbrev Label := ∀ w, (A w).I
abbrev Points (j : A.Label) := ∀ w, ((A w).C (j w)).points
abbrev Center := ∀ w, (A w).Z

/-- The componentwise compact subgroups together. -/
def level (j : A.Label) : Subgroup (A.Points j) :=
  Subgroup.pi Set.univ (fun w => (A w).K (j w))

/-- The central action in the argument of a test. -/
def translate (j : A.Label) (z : A.Center) (x : A.Points j) : A.Points j :=
  fun w => (A w).embed (j w) (z w) * x w

/-- The product inverse character at infinity. -/
def multiplier (z : A.Center) : ℂ := ∏ w, (((A w).χ (z w))⁻¹ : ℂˣ).val

/-- All the coordinate functions of a single family are smooth, using the same
real parameter manifold in every factor. -/
def IsPlot (j : A.Label) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M] (p : M → A.Points j) : Prop :=
  ∀ w, let K := AtPlace F (.inl w)
       let G := ((A w).C (j w)).G
       G.CoordinateSmooth (CommAlgCat.of K K) (InfinitePlace.Completion.extensionEmbedding w)
         𝓘(ℝ, E) (fun x => GaloisPointComparison.rationalCoeffEquiv K G (p x w))

/-- Smoothness in all variables jointly. -/
def smooth (j : A.Label) : Submodule ℂ (A.Points j → ℂ) where
  carrier := {f | ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type) [TopologicalSpace M] [ChartedSpace E M] (p : M → A.Points j),
    A.IsPlot (E := E) j p → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x => f (p x))}
  zero_mem' := by
    intro E _ _ M _ _ p hp
    exact contMDiff_const
  add_mem' := by
    intro f g hf hg E _ _ M _ _ p hp
    exact (hf E M p hp).add (hg E M p hp)
  smul_mem' := by
    intro z f hf E _ _ M _ _ p hp
    exact (((ContinuousLinearMap.mul ℝ ℂ) z).contDiff.contMDiff).comp (hf E M p hp)

/-- Inverse equivariance, two-sided compact finiteness and compact support modulo
the centre on the whole archimedean product. -/
def componentTests (j : A.Label) : Submodule ℂ (A.Points j → ℂ) where
  carrier := {f | f ∈ A.smooth j ∧ f ∈ biFinite (A.level j) ∧
    (∀ z x, f (A.translate j z x) = A.multiplier z * f x) ∧
    ∃ L : Set (A.Points j), IsCompact L ∧ ∀ x, f x ≠ 0 → ∃ z, A.translate j z x ∈ L}
  zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem _, by simp, ∅, isCompact_empty, by simp⟩
  add_mem' := by
    rintro f g ⟨hf, kf, cf, L, hL, sf⟩ ⟨hg, kg, cg, U, hU, sg⟩
    refine ⟨Submodule.add_mem _ hf hg, Submodule.add_mem _ kf kg, ?_, L ∪ U, hL.union hU, ?_⟩
    · intro z x
      simp only [Pi.add_apply, cf, cg, mul_add]
    · intro x hx
      by_cases h : f x = 0
      · obtain ⟨z, hz⟩ := sg x (by simpa [h] using hx)
        exact ⟨z, Or.inr hz⟩
      · obtain ⟨z, hz⟩ := sf x h
        exact ⟨z, Or.inl hz⟩
  smul_mem' := by
    rintro c f ⟨hf, kf, cf, L, hL, sf⟩
    refine ⟨Submodule.smul_mem _ c hf, Submodule.smul_mem _ c kf, ?_, L, hL, ?_⟩
    · intro z x
      simp only [Pi.smul_apply, cf, smul_eq_mul, mul_left_comm c]
    · exact fun x hx => sf x fun h => hx (by simp [h])

abbrev Test := ∀ j, A.componentTests j

theorem smooth_product (j : A.Label) (f : ∀ w, (A w).Test) :
    (fun x : A.Points j => ∏ w, (f w (j w)).val (x w)) ∈ A.smooth j := by
  intro E _ _ M _ _ p hp
  letI : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ :=
    ⟨(((ContinuousLinearMap.mul ℝ ℂ).contDiff.contMDiff).comp
      contMDiff_fst).clm_apply contMDiff_snd⟩
  apply contMDiff_finsetProd (f := fun w x => (f w (j w)).val (p x w))
  intro w _
  let K := AtPlace F (.inl w)
  let G := ((A w).C (j w)).G
  let e := GaloisPointComparison.rationalCoeffEquiv K G
  have hf : G.IsPlotSmooth (CommAlgCat.of K K) (InfinitePlace.Completion.extensionEmbedding w)
      (fun y => (f w (j w)).val (e.symm y)) := (f w (j w)).property.1.1
  simpa only [MulEquiv.symm_apply_apply] using hf E M (fun x => e (p x w)) (hp w)

/-- Product of individual local tests, included in the joint smooth space. -/
def pure (f : ∀ w, (A w).Test) : A.Test := fun j =>
  ⟨fun x => ∏ w, (f w (j w)).val (x w), by
    refine ⟨A.smooth_product j f, ?_, ?_, ?_⟩
    · exact biFinite_product (fun w => (A w).K (j w)) (fun w => (f w (j w)).val)
        (fun w => (f w (j w)).property.1.2)
    · intro z x
      simp only [translate, multiplier, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun w _ => (f w (j w)).property.2.1 (z w) (x w)
    · choose L hL h using fun w => (f w (j w)).property.2.2
      refine ⟨_, isCompact_pi_infinite hL, ?_⟩
      intro x hx
      choose z hz using fun w => h w (x w) ((Finset.prod_ne_zero_iff.mp hx) w (Finset.mem_univ _))
      exact ⟨z, hz⟩⟩

@[simp] theorem pure_apply (f : ∀ w, (A w).Test) (j : A.Label) (x : A.Points j) :
    (A.pure f j).val x = ∏ w, (f w (j w)).val (x w) := rfl

end InfiniteData
end Langlands.Endoscopy.Global
