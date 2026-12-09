import Langlands.Representation.KFiniteDual
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # The polynomial action induced by a linear representation -/

open Function MvPolynomial

set_option autoImplicit false

namespace Langlands.Algebra.PolynomialRepresentation

variable {k G V ι : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

variable (b : Module.Basis ι k V) (ρ : Representation k G V)

local notation "P" => MvPolynomial ι k

/-- Identify vectors in the generating space with linear polynomials using a basis. -/
noncomputable def generator : V →ₗ[k] P :=
  b.constr k X

@[simp]
theorem generator_basis (i : ι) : generator b (b i) = X i :=
  b.constr_basis k X i

/-- Extend the transformation of the linear generators to an algebra map. -/
noncomputable def algebraMapAt (g : G) : P →ₐ[k] P :=
  aeval fun i ↦ generator b (ρ g (b i))

@[simp]
theorem algebraMapAt_generator (g : G) (v : V) :
    algebraMapAt b ρ g (generator b v) = generator b (ρ g v) := by
  have h : (algebraMapAt b ρ g).toLinearMap.comp (generator b) =
      (generator b).comp (ρ g) := b.ext fun i ↦ by
    simp [algebraMapAt]
  exact DFunLike.congr_fun h v

/-- The representation on the polynomial algebra induced by a linear representation. -/
noncomputable def induced : Representation k G P where
  toFun g := (algebraMapAt b ρ g).toLinearMap
  map_one' := by
    have h : algebraMapAt b ρ 1 = AlgHom.id k P := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [algebraMapAt]
    exact congrArg AlgHom.toLinearMap h
  map_mul' g h := by
    have e : algebraMapAt b ρ (g * h) = (algebraMapAt b ρ g).comp (algebraMapAt b ρ h) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply]
      simp only [algebraMapAt, aeval_X] at ⊢
      change generator b (ρ (g * h) (b i)) =
        algebraMapAt b ρ g (generator b (ρ h (b i)))
      rw [algebraMapAt_generator, map_mul, Module.End.mul_apply]
    exact congrArg AlgHom.toLinearMap e

theorem induced_apply (g : G) (p : P) : induced b ρ g p = algebraMapAt b ρ g p := rfl

theorem induced_multiplicative :
    Langlands.Algebra.CanonicalReynolds.IsMultiplicative (induced b ρ) :=
  ⟨fun g ↦ map_one (algebraMapAt b ρ g), fun g ↦ map_mul (algebraMapAt b ρ g)⟩

private theorem aeval_isWeightedHomogeneous {w : ι → ℕ} (f : ι → P)
    (hf : ∀ i, (f i).IsWeightedHomogeneous w (w i)) {n : ℕ} {p : P}
    (hp : p.IsWeightedHomogeneous w n) : (aeval f p).IsWeightedHomogeneous w n := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp [isWeightedHomogeneous_zero]
  | add p q hp hq hp' hq' => rw [map_add]; exact hp'.add hq'
  | monomial d r hd =>
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
    apply IsWeightedHomogeneous.C_mul
    rw [← hd, Finsupp.weight_apply, Finsupp.sum]
    exact IsWeightedHomogeneous.prod _ _ _ fun i _ ↦ (hf i).pow _

/-- The action preserves a weighted grading when coordinates mix only
with coordinates of the same weight. -/
theorem induced_isWeightedHomogeneous (w : ι → ℕ)
    (hw : ∀ g i j, b.repr (ρ g (b i)) j ≠ 0 → w j = w i)
    (g : G) {n : ℕ} {p : P} (hp : p.IsWeightedHomogeneous w n) :
    (induced b ρ g p).IsWeightedHomogeneous w n := by
  apply aeval_isWeightedHomogeneous _ _ hp
  intro i
  rw [generator, Module.Basis.constr_apply, Finsupp.sum]
  apply (weightedHomogeneousSubmodule k w (w i)).sum_mem
  intro j hj
  have he := hw g i j (Finsupp.mem_support_iff.mp hj)
  exact (weightedHomogeneousSubmodule k w (w i)).smul_mem _
    (he ▸ isWeightedHomogeneous_X k w j)

theorem induced_isHomogeneous (g : G) {n : ℕ} {p : P} (hp : p.IsHomogeneous n) :
    (induced b ρ g p).IsHomogeneous n :=
  induced_isWeightedHomogeneous b ρ 1 (fun _ _ _ _ ↦ rfl) g hp

theorem totalDegree_induced_le (g : G) (p : P) :
    (induced b ρ g p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  by_cases h : induced b ρ g (monomial d (p.coeff d)) = 0
  · simp [h]
  · have hh := induced_isHomogeneous b ρ g (isHomogeneous_monomial (p.coeff d)
        (rfl : d.degree = d.degree))
    rw [hh.totalDegree h]
    exact le_totalDegree hd

section Complex

variable {U : Type*} [AddCommGroup U] [Module ℂ U]
  (basis : Module.Basis ι ℂ U) (τ : Representation ℂ G U)

local notation "Q" => MvPolynomial ι ℂ

variable [TopologicalSpace G] in
private theorem continuous_coeff
    (hcont : ∀ (v : U) (l : U →ₗ[ℂ] ℂ), Continuous fun g ↦ l (τ g v))
    (p : Q) (m : ι →₀ ℕ) :
    Continuous fun g ↦ (induced basis τ g p).coeff m := by
  classical
  induction p using MvPolynomial.induction_on generalizing m with
  | C a =>
    simpa only [induced_apply, algebraMapAt, aeval_C, algebraMap_eq] using
      (continuous_const : Continuous fun _ : G ↦ (C a : Q).coeff m)
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add]
    exact (hp m).add (hq m)
  | mul_X p i hp =>
    change Continuous fun g ↦ (algebraMapAt basis τ g (p * X i)).coeff m
    simp only [map_mul, coeff_mul]
    apply continuous_finsetSum
    intro a _
    apply (hp a.1).mul
    simpa only [algebraMapAt, aeval_X, LinearMap.comp_apply, lcoeff_apply] using
      hcont (basis i) ((lcoeff ℂ a.2).comp (generator basis))

variable [Fintype ι]

private theorem induced_eq_sum (p : Q) (g : G) :
    let t := (Finsupp.finite_of_degree_le (σ := ι) p.totalDegree).toFinset
    induced basis τ g p = ∑ m ∈ t, (induced basis τ g p).coeff m • monomial m 1 := by
  classical
  intro t
  let q := induced basis τ g p
  have ht : q.support ⊆ t := fun m hm ↦ (Finsupp.finite_of_degree_le p.totalDegree).mem_toFinset.mpr
    ((le_totalDegree hm).trans (totalDegree_induced_le basis τ g p))
  simp only [smul_monomial, smul_eq_mul, mul_one]
  exact q.as_sum.trans (Finset.sum_subset ht fun m _ hm ↦ by
    rw [notMem_support_iff.mp hm, monomial_zero])

variable [TopologicalSpace G] in
/-- With continuous matrix coefficients on a finite-dimensional generating
space, the induced polynomial action has continuous coefficients for all
algebraic linear functionals. -/
theorem continuous_induced_coefficient
    (hcont : ∀ (v : U) (l : U →ₗ[ℂ] ℂ), Continuous fun g ↦ l (τ g v))
    (p : Q) (l : Q →ₗ[ℂ] ℂ) : Continuous fun g ↦ l (induced basis τ g p) := by
  classical
  have he : (fun g ↦ l (induced basis τ g p)) = fun g ↦
      ∑ m ∈ (Finsupp.finite_of_degree_le (σ := ι) p.totalDegree).toFinset,
        (induced basis τ g p).coeff m * l (monomial m 1) := by
    funext g
    calc
      _ = l (∑ m ∈ (Finsupp.finite_of_degree_le (σ := ι) p.totalDegree).toFinset,
          (induced basis τ g p).coeff m • monomial m 1) :=
        congrArg l (induced_eq_sum basis τ p g)
      _ = _ := by simp
  rw [he]
  exact continuous_finsetSum _ fun m _ ↦ (continuous_coeff basis τ hcont p m).mul continuous_const

theorem isFiniteVector_induced (p : Q) : Langlands.FiniteVectors.IsFiniteVector (induced basis τ) p := by
  classical
  let t := (Finsupp.finite_of_degree_le (σ := ι) p.totalDegree).toFinset
  let E := Submodule.span ℂ (Set.range fun m : t ↦ (monomial m.val 1 : Q))
  have hE : FiniteDimensional ℂ E := .span_of_finite ℂ (Set.finite_range _)
  have he : Langlands.FiniteVectors.orbitSpan (induced basis τ) p ≤ E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    change induced basis τ g p ∈ E
    rw [induced_eq_sum basis τ p g]
    exact E.sum_mem fun m hm ↦ E.smul_mem _
      (Submodule.subset_span (Set.mem_range_self (⟨m, hm⟩ : t)))
  exact FiniteDimensional.of_injective (Submodule.inclusion he) (Submodule.inclusion_injective he)

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem isSemisimple_induced
    (hcont : ∀ (v : U) (l : U →ₗ[ℂ] ℂ), Continuous fun g ↦ l (τ g v)) :
    (induced basis τ).IsSemisimpleRepresentation :=
  (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mpr
    (KFiniteDual.isSemisimpleModule (isFiniteVector_induced basis τ)
      (continuous_induced_coefficient basis τ hcont))

end Complex

end Langlands.Algebra.PolynomialRepresentation
