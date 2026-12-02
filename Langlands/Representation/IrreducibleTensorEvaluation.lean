import Langlands.LinearAlgebra.IrreducibleRepresentationSpan
import Langlands.Representation.CommutingFamilyUniqueness
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Evaluation on the multiplicity space of a finite irreducible representation -/

noncomputable section

set_option autoImplicit false

namespace Langlands

open scoped TensorProduct MonoidAlgebra

variable {k G E V : Type*} [Field k] [Monoid G]
  [AddCommGroup E] [Module k E] [AddCommGroup V] [Module k V]

/-- Evaluation from the tensor product of the intertwiner space and the source. -/
abbrev intertwinerTensorEvaluation (α : Representation k G E) (β : Representation k G V) :
    (α.IntertwiningMap β) ⊗[k] E →ₗ[k] V :=
  CommutingFamily.evalHom α β

/-- Evaluation at a nonzero vector of an irreducible source detects every intertwiner. -/
theorem intertwiner_eval_injective (α : Representation k G E) (β : Representation k G V)
    [α.IsIrreducible] {e : E} (he : e ≠ 0) :
    Function.Injective (fun T : α.IntertwiningMap β => T e) := by
  intro T S h
  change T e = S e at h
  apply sub_eq_zero.mp
  rcases Representation.IsIrreducible.injective_or_eq_zero (T - S) with hi | hzero
  · exfalso
    apply he (hi ?_)
    change T e - S e = (T - S) 0
    rw [h, sub_self, map_zero]
  · exact hzero

private theorem intertwinerTensorEvaluation_map (α : Representation k G E)
    (β : Representation k G V) (r : k[G]) (t : (α.IntertwiningMap β) ⊗[k] E) :
    intertwinerTensorEvaluation α β (TensorProduct.map LinearMap.id (α.asAlgebraHom r) t) =
      β.asAlgebraHom r (intertwinerTensorEvaluation α β t) :=
  CommutingFamily.evalHom_lTensor α β r t

/-- Evaluation gives an embedding onto the span of the copies of a finite irreducible source. -/
theorem intertwinerTensorEvaluation_injective [IsAlgClosed k] [FiniteDimensional k E]
    (α : Representation k G E) (β : Representation k G V) [α.IsIrreducible] :
    Function.Injective (intertwinerTensorEvaluation α β) := by
  classical
  have : Nontrivial α.asModule := IsSimpleModule.nontrivial k[G] α.asModule
  have : Nontrivial E := α.asModuleEquiv.symm.surjective.nontrivial
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  let b := Module.finBasis k E
  let E' := TensorProduct.equivFinsuppOfBasisRight (M := α.IntertwiningMap β) b
  intro s t hst
  apply E'.injective
  apply Finsupp.ext
  intro i
  apply intertwiner_eval_injective α β he
  let D := (b.coord i).smulRight e
  have hD (u : (α.IntertwiningMap β) ⊗[k] E) :
      intertwinerTensorEvaluation α β (TensorProduct.map LinearMap.id D u) = (E' u i) e := by
    induction u using TensorProduct.inductionOn with
    | tmul T x =>
      simp only [E', TensorProduct.map_tmul, LinearMap.id_apply,
        TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, ← Module.Basis.coord_apply,
        D, LinearMap.smulRight_apply, CommutingFamily.evalHom_tmul, map_smul]
      rfl
    | add u v hu hv =>
      rw [map_add, map_add, hu, hv, map_add, Finsupp.add_apply]
      rfl
  obtain ⟨r, hr⟩ := LinearAlgebra.asAlgebraHom_surjective_of_irreducible α D
  change (E' s i) e = (E' t i) e
  rw [← hD s, ← hD t, ← hr, intertwinerTensorEvaluation_map, intertwinerTensorEvaluation_map, hst]

end Langlands
