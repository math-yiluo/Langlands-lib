import Langlands.Algebra.PerfectTensorPairingBaseChange
import Langlands.Algebra.IdealTensorRelation
import Langlands.Algebra.ResidueSurjectiveBijective

/-! # Perfect tensors after extension of scalars to a quotient ring -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Algebra

open Langlands.Algebra.IdealTensorRelation (exists_eq_one_tmul)

variable {R : Type*} [CommRing R] (I : Ideal R)
  {M N M' N' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M'] [Module (R ⧸ I) M'] [AddCommGroup N'] [Module (R ⧸ I) N']
  (e : (R ⧸ I) ⊗[R] M ≃ₗ[R ⧸ I] M') (f : (R ⧸ I) ⊗[R] N ≃ₗ[R ⧸ I] N')

/-- Every element of the chosen scalar extension to a quotient ring is the image of
an element of the original module. -/
theorem exists_eq_extend (y : M') : ∃ x : M, e ((1 : R ⧸ I) ⊗ₜ[R] x) = y := by
  obtain ⟨x, hx⟩ := exists_eq_one_tmul I (e.symm y)
  exact ⟨x, by rw [← hx, e.apply_symm_apply]⟩

/-- On a projective module, every functional on the scalar extension to a quotient
ring is the extension of a functional. -/
theorem exists_extendFunctional_eq [Module.Projective R M] (φ' : Module.Dual (R ⧸ I) M') :
    ∃ φ : Module.Dual R M, extendFunctional e φ = φ' := by
  let g : M →ₗ[R] R ⧸ I :=
    { toFun := fun x => φ' (e ((1 : R ⧸ I) ⊗ₜ[R] x))
      map_add' := fun x y => by rw [TensorProduct.tmul_add, map_add, map_add]
      map_smul' := fun r x => by
        rw [RingHom.id_apply, TensorProduct.tmul_smul,
          ← algebraMap_smul (R ⧸ I) r ((1 : R ⧸ I) ⊗ₜ[R] x), map_smul, map_smul,
          algebraMap_smul] }
  obtain ⟨φ, hφ⟩ := Module.projective_lifting_property (Ideal.Quotient.mkₐ R I).toLinearMap g
    Ideal.Quotient.mk_surjective
  refine ⟨φ, LinearMap.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := exists_eq_extend I e y
  rw [extendFunctional_one_tmul]
  exact LinearMap.congr_fun hφ x

/-- A perfect tensor of finite free modules of the same rank stays perfect after
extension of scalars to a nontrivial quotient ring. -/
theorem extendPairingTensor_bijective [Nontrivial R] [Nontrivial (R ⧸ I)]
    [Module.Free R M] [Module.Finite R M] [Module.Free R N] [Module.Finite R N]
    (t : M ⊗[R] N) (hrank : Module.finrank R M = Module.finrank R N)
    (ht : Function.Bijective (tensorContraction t)) :
    Function.Bijective (tensorContraction (extendPairingTensor e f t)) := by
  have : Module.Free (R ⧸ I) M' := Module.Free.of_equiv e
  have : Module.Finite (R ⧸ I) M' := Module.Finite.equiv e
  have : Module.Free (R ⧸ I) N' := Module.Free.of_equiv f
  have : Module.Finite (R ⧸ I) N' := Module.Finite.equiv f
  have hM' : Module.finrank (R ⧸ I) M' = Module.finrank R M :=
    e.finrank_eq.symm.trans Module.finrank_baseChange
  have hN' : Module.finrank (R ⧸ I) N' = Module.finrank R N :=
    f.finrank_eq.symm.trans Module.finrank_baseChange
  have hD : Module.finrank (R ⧸ I) (Module.Dual (R ⧸ I) M') = Module.finrank (R ⧸ I) N' := by
    rw [← (Module.Free.chooseBasis (R ⧸ I) M').toDualEquiv.finrank_eq, hM', hN', hrank]
  apply bijective_of_surjective_of_finrank_eq hD
  intro y
  obtain ⟨x, rfl⟩ := exists_eq_extend I f y
  obtain ⟨φ, hφ⟩ := ht.2 x
  exact ⟨extendFunctional e φ, by rw [tensorContraction_extendPairingTensor, hφ]⟩

end Langlands.Algebra
