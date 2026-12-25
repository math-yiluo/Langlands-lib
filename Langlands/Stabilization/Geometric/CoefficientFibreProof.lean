import Langlands.Stabilization.Geometric.CoefficientFibre

/-! # Inversion and separation of the geometric coefficients on a semisimple part -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open Module

universe u v w x y

namespace CoefficientFibre

variable {H : Type u} [AddCommGroup H] [Module ℂ H]
    {U : Submodule ℂ (H →ₗ[ℂ] ℂ)} {Γ : Type v} {D : Type w} {P : Type x}

/-- Evaluation of the basis reconstruction on a test. -/
theorem expansion_eq (A : Basis Γ ℂ U) (a : Γ →₀ ℂ) (f : H) :
    expansion A a f = (A.repr.symm a).val f := by
  rw [A.repr_symm_apply, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [expansion, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

/-- Matrix entries of a change of basis applied to a finite vector. -/
theorem change_apply (A : Basis Γ ℂ U) (B : Basis D ℂ U) (a : Γ →₀ ℂ) (δ : D) :
    B.repr (A.repr.symm a) δ = ∑ γ ∈ a.support, a γ * B.repr (A γ) δ := by
  simp only [A.repr_symm_apply, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
    map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]

/-- Equality of the two finite expansions on every test detects their coordinates. -/
theorem expansion_injective (A : Basis Γ ℂ U) {a a' : Γ →₀ ℂ} :
    (∀ f, expansion A a f = expansion A a' f) ↔ a = a' := by
  constructor
  · intro h
    apply A.repr.symm.injective
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    simpa only [expansion_eq] using h f
  · rintro rfl f
    rfl

end CoefficientFibre

open CoefficientFibre

/-- The coefficient formulas, the inversion in the second basis, the evaluation identities
and the coefficient and stability criteria on one subspace of distributions. -/
theorem coefficientFibre : CoefficientFibreStatement.{u,v,w,x,y} := by
  intro H _ _ U Γ D P A B a t ι c L _ _ q s hstable R b E
  have hE : E false = A.repr R := by simp [E, endoscopicCoeff]
  have hb : B.repr.symm b = residual A a R := B.repr.symm_apply_apply _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ => expansion_injective A, ?_⟩
  · intro γ
    simp only [R, proper, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
      map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [mul_comm (ι p) (c p), mul_assoc]
  · intro δ
    simpa only [b, stableCoeff, residual, map_sub, LinearEquiv.symm_apply_apply,
      Finsupp.sub_apply] using change_apply A B (a - A.repr R) δ
  · intro qs γ
    cases qs
    · simp [hE]
    · simp only [E, endoscopicCoeff, ite_true, map_add, Finsupp.add_apply, change_apply B A]
  · intro b'
    simp only [endoscopicCoeff, ite_true, b, stableCoeff, residual]
    rw [← A.repr.eq_symm_apply, add_comm, ← eq_sub_iff_add_eq, B.repr.symm_apply_eq]
  · intro f
    rw [expansion_eq, hE, LinearEquiv.symm_apply_apply]
    simp only [R, proper, Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum,
      Submodule.coe_smul_of_tower, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [mul_comm (ι p) (c p), mul_assoc]
  · intro f
    simp only [expansion_eq, hb, residual, hE, LinearEquiv.symm_apply_apply,
      Submodule.coe_sub, LinearMap.sub_apply]
  · simp only [expansion_eq]
    rw [hstable, B.mem_span_image, LinearEquiv.apply_symm_apply]
    constructor
    · intro h δ hδ
      by_contra hne
      exact hδ (h (Finsupp.mem_support_iff.mpr hne))
    · intro h δ hδ
      by_contra hnot
      exact Finsupp.mem_support_iff.mp hδ (h δ hnot)

end Langlands.Stabilization.Geometric
