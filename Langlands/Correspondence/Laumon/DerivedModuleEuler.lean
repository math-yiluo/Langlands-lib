import Langlands.Correspondence.Laumon.WeilCompactEuler
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Cohomology dimensions of a distinguished triangle of vector-space complexes

The long exact cohomology sequence controls finiteness and signed dimensions of the third
vertex. This is the linear algebra of the specialization sequence in Laumon (1987), (2.3.2).
-/

noncomputable section

universe v w

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DerivedCategory

variable {R : Type w} [Field R] [HasDerivedCategory (ModuleCat.{v} R)]

/-- The signed sum of the cohomology dimensions of a complex of vector spaces. -/
def moduleEulerCharacteristic (C : DerivedCategory (ModuleCat.{v} R)) : ℤ :=
  ∑ᶠ n : ℤ, (n.negOnePow : ℤ) * (Module.finrank R ((homologyFunctor (ModuleCat.{v} R) n).obj C) : ℤ)

/-- If the first two vertices of a distinguished triangle have finite-dimensional cohomology,
then so does the third vertex. -/
theorem finite_homology_obj₃_of_distTriang (T : Triangle (DerivedCategory (ModuleCat.{v} R)))
    (hT : T ∈ distTriang _) (h₁ : ∀ n : ℤ, Module.Finite R ((homologyFunctor (ModuleCat.{v} R) n).obj T.obj₁))
    (h₂ : ∀ n : ℤ, Module.Finite R ((homologyFunctor (ModuleCat.{v} R) n).obj T.obj₂)) (n : ℤ) :
    Module.Finite R ((homologyFunctor (ModuleCat.{v} R) n).obj T.obj₃) := by
  let g := ((homologyFunctor (ModuleCat.{v} R) n).map T.mor₂).hom
  let δ := (HomologySequence.δ T n (n + 1) rfl).hom
  have := h₂ n
  have := h₁ (n + 1)
  have hExact : LinearMap.range g = LinearMap.ker δ :=
    (HomologySequence.exact₃ T hT n (n + 1) rfl).moduleCat_range_eq_ker
  refine Module.Finite.of_exact (f := g) (g := δ.rangeRestrict) ?_ δ.surjective_rangeRestrict
  rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, hExact]

/-- Additivity of the signed cohomology dimensions along a distinguished triangle with
finite-dimensional cohomology of finite support. -/
theorem moduleEulerCharacteristic_of_distTriang (T : Triangle (DerivedCategory (ModuleCat.{v} R)))
    (hT : T ∈ distTriang _) (h₁ : ∀ n : ℤ, Module.Finite R ((homologyFunctor (ModuleCat.{v} R) n).obj T.obj₁))
    (h₂ : ∀ n : ℤ, Module.Finite R ((homologyFunctor (ModuleCat.{v} R) n).obj T.obj₂))
    (s₂ : (Function.support fun n : ℤ ↦ Module.finrank R ((homologyFunctor (ModuleCat.{v} R) n).obj T.obj₂)).Finite)
    (s₃ : (Function.support fun n : ℤ ↦ Module.finrank R ((homologyFunctor (ModuleCat.{v} R) n).obj T.obj₃)).Finite) :
    moduleEulerCharacteristic T.obj₂ =
      moduleEulerCharacteristic T.obj₁ + moduleEulerCharacteristic T.obj₃ := by
  let := h₁
  let := h₂
  let := finite_homology_obj₃_of_distTriang T hT h₁ h₂
  exact finsum_negOnePow_finrank_of_exact
    (fun n ↦ ((homologyFunctor (ModuleCat.{v} R) n).map T.mor₁).hom)
    (fun n ↦ ((homologyFunctor (ModuleCat.{v} R) n).map T.mor₂).hom)
    (fun n ↦ (HomologySequence.δ T n (n + 1) rfl).hom)
    (fun n ↦ LinearMap.exact_iff.mpr (HomologySequence.exact₂ T hT n).moduleCat_range_eq_ker.symm)
    (fun n ↦ LinearMap.exact_iff.mpr
      (HomologySequence.exact₃ T hT n (n + 1) rfl).moduleCat_range_eq_ker.symm)
    (fun n ↦ LinearMap.exact_iff.mpr
      (HomologySequence.exact₁ T hT n (n + 1) rfl).moduleCat_range_eq_ker.symm)
    s₂ s₃

/-- The Euler characteristic of a complex with cohomology only in degree `d` is the
cohomology dimension in that degree multiplied by `(-1)^d`. -/
theorem moduleEulerCharacteristic_of_concentrated (C : DerivedCategory (ModuleCat.{v} R))
    (d : ℤ) (h : ∀ n : ℤ, n ≠ d → IsZero ((homologyFunctor (ModuleCat.{v} R) n).obj C)) :
    moduleEulerCharacteristic C = (d.negOnePow : ℤ) * (Module.finrank R ((homologyFunctor (ModuleCat.{v} R) d).obj C) : ℤ) := by
  classical
  unfold moduleEulerCharacteristic
  rw [finsum_eq_sum_of_support_subset (s := {d})]
  · exact Finset.sum_singleton _ _
  · intro n hn
    rw [Finset.coe_singleton, Set.mem_singleton_iff]
    by_contra hnd
    have := ModuleCat.subsingleton_of_isZero (h n hnd)
    simp [Module.finrank_zero_of_subsingleton] at hn

end DerivedCategory
