import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Eigenvalues of intertwined operators -/

open scoped TensorProduct

namespace Langlands.LinearAlgebra

variable {R : Type*} [CommRing R]
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

private theorem hasEigenvalue_of_intertwines (e : M ≃ₗ[R] N)
    {f : Module.End R M} {g : Module.End R N} (h : ∀ x, e (f x) = g (e x))
    {z : R} (hz : f.HasEigenvalue z) : g.HasEigenvalue z := by
  obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
  have hn : x ≠ 0 := (Module.End.hasEigenvector_iff.mp hx).2
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := e x)
  exact Module.End.hasEigenvector_iff.mpr
    ⟨Module.End.mem_eigenspace_iff.mpr (by rw [← h, hx.apply_eq_smul, map_smul]),
      fun he => hn (e.injective (he.trans e.map_zero.symm))⟩

/-- A linear equivalence intertwining two operators preserves their eigenvalues. -/
theorem hasEigenvalue_iff_of_intertwines (e : M ≃ₗ[R] N)
    {f : Module.End R M} {g : Module.End R N} (h : ∀ x, e (f x) = g (e x)) (z : R) :
    f.HasEigenvalue z ↔ g.HasEigenvalue z := by
  refine ⟨hasEigenvalue_of_intertwines e h, hasEigenvalue_of_intertwines e.symm ?_⟩
  intro x
  apply e.injective
  rw [e.apply_symm_apply, h, e.apply_symm_apply]

/-- An intertwining equivalence extends to an eigenvalue comparison over an algebra. -/
theorem hasEigenvalue_baseChange_iff (S : Type*) [CommRing S] [Algebra R S]
    (e : M ≃ₗ[R] N) {f : Module.End R M} {g : Module.End R N}
    (h : ∀ x, e (f x) = g (e x)) (z : S) :
    Module.End.HasEigenvalue (f.baseChange S) z ↔ Module.End.HasEigenvalue (g.baseChange S) z := by
  let eS := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S) e
  refine hasEigenvalue_iff_of_intertwines eS ?_ z
  have he : eS.toLinearMap.comp (f.baseChange S) = (g.baseChange S).comp eS.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro s x
    simp only [eS, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_tmul,
      TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply, h]
  exact DFunLike.congr_fun he

/-- An intertwining equivalence after projecting scalars compares eigenvalues
after a further scalar extension along a tower of algebras. -/
theorem hasEigenvalue_iteratedBaseChange_iff
    {S F C : Type*} [CommRing S] [CommRing F] [CommRing C]
    [Algebra R S] [Algebra S F] [Algebra R F] [IsScalarTower R S F] [Algebra F C]
    {P : Type*} [AddCommGroup P] [Module S P]
    (e : S ⊗[R] M ≃ₗ[S] P) {f : Module.End R M} {g : Module.End S P}
    (h : ∀ x : M, e (1 ⊗ₜ[R] f x) = g (e (1 ⊗ₜ[R] x))) (z : C) :
    Module.End.HasEigenvalue ((f.baseChange F).baseChange C) z ↔
      Module.End.HasEigenvalue ((g.baseChange F).baseChange C) z := by
  let eF : F ⊗[R] M ≃ₗ[F] F ⊗[S] P :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R S F F M).symm.trans
      (TensorProduct.AlgebraTensorModule.congr (.refl F F) e)
  have he (a : F) (x : M) : eF (a ⊗ₜ x) = a ⊗ₜ e (1 ⊗ₜ x) := by
    simp only [eF, LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
      TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply]
  have hF : eF.toLinearMap.comp (f.baseChange F) = (g.baseChange F).comp eF.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_tmul, he, h]
  exact hasEigenvalue_baseChange_iff C eF (f := f.baseChange F) (g := g.baseChange F)
    (fun x => DFunLike.congr_fun hF x) z

end Langlands.LinearAlgebra
