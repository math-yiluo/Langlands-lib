import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Complex.Basic

/-! # Finite-dimensional spaces of functions

A finite-dimensional space of complex functions on a set has a reproducing formula through
finitely many point evaluations, and a finite sum of products of functions from two spaces
determines the corresponding sum of products of the values of two linear functionals. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockFiniteSpans

open Module

variable {X Y : Type*}

/-- Point evaluations span the dual of a finite-dimensional space of functions, so every vector
is reproduced from its values at finitely many points. -/
theorem exists_reproducing (S : Submodule ℂ (Y → ℂ)) [FiniteDimensional ℂ S] :
    ∃ (F : Finset Y) (e : Y → Y → ℂ), (∀ y, e y ∈ S) ∧ ∀ v ∈ S, v = ∑ y ∈ F, v y • e y := by
  classical
  let b := Module.finBasis ℂ S
  let ev : Y → Module.Dual ℂ S := fun y => (LinearMap.proj y).comp S.subtype
  have hspan : ∀ i, b.coord i ∈ Submodule.span ℂ (Set.range ev) := by
    intro i
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro v hv
    have hv0 : v = 0 := by
      apply Subtype.ext
      funext y
      have := (Submodule.mem_iInf _).mp hv y
      simpa [ev] using this
    simp [hv0]
  choose c hc using fun i => (Finsupp.mem_span_range_iff_exists_finsupp).mp (hspan i)
  let F : Finset Y := Finset.univ.biUnion fun i => (c i).support
  refine ⟨F, fun y => ∑ i, c i y • ((b i : S) : Y → ℂ), fun y => ?_, fun v hv => ?_⟩
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b i).2
  · have hcoord : ∀ i, b.repr ⟨v, hv⟩ i = ∑ y ∈ F, c i y * v y := by
      intro i
      rw [← Basis.coord_apply, ← hc i]
      have hsub : (c i).support ⊆ F := fun y hy => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hy⟩
      rw [Finsupp.sum_of_support_subset _ hsub _ (fun y _ => zero_smul ℂ (ev y))]
      simp [ev]
    have hv' : v = ∑ i, b.repr ⟨v, hv⟩ i • ((b i : S) : Y → ℂ) := by
      have := congrArg Subtype.val (b.sum_repr ⟨v, hv⟩)
      rw [Submodule.coe_sum] at this
      simp only [Submodule.coe_smul] at this
      exact this.symm
    symm
    calc ∑ y ∈ F, v y • ∑ i, c i y • ((b i : S) : Y → ℂ)
        = ∑ i, (∑ y ∈ F, c i y * v y) • ((b i : S) : Y → ℂ) := by
          simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
          rw [mul_comm]
      _ = ∑ i, b.repr ⟨v, hv⟩ i • ((b i : S) : Y → ℂ) := by simp_rw [hcoord]
      _ = v := hv'.symm

/-- A linear functional on a finite-dimensional space of functions is a finite linear combination
of point evaluations. -/
theorem exists_eval_combination (S : Submodule ℂ (Y → ℂ)) [FiniteDimensional ℂ S]
    {E : Type*} [AddCommGroup E] [Module ℂ E] (L : S →ₗ[ℂ] E) :
    ∃ (F : Finset Y) (c : Y → E), ∀ v : S, L v = ∑ y ∈ F, (v : Y → ℂ) y • c y := by
  obtain ⟨F, e, he, hrep⟩ := exists_reproducing S
  refine ⟨F, fun y => L ⟨e y, he y⟩, fun v => ?_⟩
  have hv : v = ∑ y ∈ F, (v : Y → ℂ) y • (⟨e y, he y⟩ : S) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simpa only [Submodule.coe_smul] using hrep v.1 v.2
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [map_smul]

/-- Two finite sums of products representing the same function of two variables give the same
sum of products of values of linear functionals. -/
theorem sum_map_mul_eq {ι κ : Type*} {A : Submodule ℂ (X → ℂ)} {B : Submodule ℂ (Y → ℂ)}
    (L₁ : A →ₗ[ℂ] ℂ) (L₂ : B →ₗ[ℂ] ℂ) (s : Finset ι) (s' : Finset κ)
    (α : ι → A) (β : ι → B) (α' : κ → A) (β' : κ → B)
    (h : ∀ x y, ∑ i ∈ s, (α i : X → ℂ) x * (β i : Y → ℂ) y =
      ∑ j ∈ s', (α' j : X → ℂ) x * (β' j : Y → ℂ) y) :
    ∑ i ∈ s, L₁ (α i) * L₂ (β i) = ∑ j ∈ s', L₁ (α' j) * L₂ (β' j) := by
  have h₁ : ∀ y, ∑ i ∈ s, (β i : Y → ℂ) y • α i = ∑ j ∈ s', (β' j : Y → ℂ) y • α' j := by
    intro y
    apply Subtype.ext
    funext x
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    simpa only [mul_comm] using h x y
  have h₂ : ∑ i ∈ s, L₁ (α i) • β i = ∑ j ∈ s', L₁ (α' j) • β' j := by
    apply Subtype.ext
    funext y
    have := congrArg L₁ (h₁ y)
    simp only [map_sum, map_smul, smul_eq_mul] at this
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    simpa only [mul_comm] using this
  have := congrArg L₂ h₂
  simpa only [map_sum, map_smul, smul_eq_mul] using this

end Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockFiniteSpans
