import Mathlib.LinearAlgebra.ExteriorAlgebra.BaseChange
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.TensorProduct.Decomposition

/-! # Extension of scalars on homogeneous exterior powers -/

noncomputable section

open scoped TensorProduct

namespace Langlands.LinearAlgebra.ExteriorPower

variable (R S M : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M]

private lemma baseChangeAlgebra_ιMulti (n : ℕ) (s : S) (v : Fin n → M) :
    ExteriorAlgebra.baseChangeEquiv R M S (s ⊗ₜ[R] ExteriorAlgebra.ιMulti R n v) =
      s • ExteriorAlgebra.ιMulti S n (fun i => (1 : S) ⊗ₜ[R] v i) := by
  have hone : ExteriorAlgebra.baseChangeEquiv R M S
      ((1 : S) ⊗ₜ[R] ExteriorAlgebra.ιMulti R n v) =
        ExteriorAlgebra.ιMulti S n (fun i => (1 : S) ⊗ₜ[R] v i) := by
    let f := ((ExteriorAlgebra.baseChangeEquiv R M S).restrictScalars R).toAlgHom.comp
      (Algebra.TensorProduct.includeRight :
        ExteriorAlgebra R M →ₐ[R] S ⊗[R] ExteriorAlgebra R M)
    change f (ExteriorAlgebra.ιMulti R n v) = _
    rw [ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
    congr 2
    funext i
    exact ExteriorAlgebra.baseChangeEquiv_apply R M S 1 (v i)
  rw [← hone, ← map_smul]
  congr 1
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private lemma span_unit_tmul :
    Submodule.span S (Set.range (TensorProduct.mk R S M 1)) = ⊤ := by
  have h := (Submodule.baseChange_eq_span (p := (⊤ : Submodule R M)) (A := S)).symm.trans
    (Submodule.baseChange_top (R := R) (M := M) (A := S))
  rwa [Submodule.map_coe, Submodule.top_coe, Set.image_univ] at h

private lemma baseChange_map_degree (n : ℕ) :
    ((⋀[R]^n M).baseChange S).map (ExteriorAlgebra.baseChangeEquiv R M S).toLinearMap =
      ⋀[S]^n (S ⊗[R] M) := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree R n, Submodule.baseChange_span,
    Submodule.map_span, ← exteriorPower.ιMulti_span_fixedDegree_of_span_eq_top S n _
      (span_unit_tmul R S M)]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_range, AlgEquiv.toLinearMap_apply, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, rfl⟩
    refine ⟨fun i => (1 : S) ⊗ₜ[R] v i, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨v i, rfl⟩
    · symm
      simpa only [one_smul, TensorProduct.mk_apply] using baseChangeAlgebra_ιMulti R S M n 1 v
  · rintro ⟨v, hv, rfl⟩
    choose w hw using fun i => hv (Set.mem_range_self i)
    refine ⟨(1 : S) ⊗ₜ[R] ExteriorAlgebra.ιMulti R n w, ?_, ?_⟩
    · exact ⟨ExteriorAlgebra.ιMulti R n w, ⟨w, rfl⟩, rfl⟩
    · rw [baseChangeAlgebra_ιMulti, one_smul]
      exact congrArg (ExteriorAlgebra.ιMulti S n) (funext hw)

/-- Extension of scalars commutes with each exterior power. -/
def baseChangeEquiv (n : ℕ) : S ⊗[R] (⋀[R]^n M) ≃ₗ[S] ⋀[S]^n (S ⊗[R] M) :=
  (LinearEquiv.ofBijective _ (DirectSum.toBaseChange_bijective (fun i => ⋀[R]^i M) n)).trans
    ((ExteriorAlgebra.baseChangeEquiv R M S).toLinearEquiv.ofSubmodules
      ((⋀[R]^n M).baseChange S) _ (baseChange_map_degree R S M n))

/-- The homogeneous equivalence is induced by the exterior algebra equivalence. -/
lemma coe_baseChangeEquiv_tmul (n : ℕ) (s : S) (x : ⋀[R]^n M) :
    (baseChangeEquiv R S M n (s ⊗ₜ[R] x) : ExteriorAlgebra S (S ⊗[R] M)) =
      ExteriorAlgebra.baseChangeEquiv R M S (s ⊗ₜ[R] (x : ExteriorAlgebra R M)) := rfl

@[simp]
lemma baseChangeEquiv_tmul_ιMulti (n : ℕ) (s : S) (v : Fin n → M) :
    baseChangeEquiv R S M n (s ⊗ₜ[R] exteriorPower.ιMulti R n v) =
      s • exteriorPower.ιMulti S n (fun i => (1 : S) ⊗ₜ[R] v i) := by
  apply Subtype.ext
  exact baseChangeAlgebra_ιMulti R S M n s v

end Langlands.LinearAlgebra.ExteriorPower
