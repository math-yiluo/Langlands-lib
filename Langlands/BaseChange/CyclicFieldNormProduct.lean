import Langlands.BaseChange.CyclicNormDeterminant
import Langlands.Group.GL.RankOneDeterminant
import Mathlib.RingTheory.Norm.Transitivity

/-!
# The field norm of a cyclic extension as a product of conjugates

For a cyclic field extension with chosen generator `σ` of degree `l`, the
algebra norm of `x` is the product of `σ ^ i x` for `i < l`. In rank one the
cyclic matrix norm of a scalar matrix is therefore the base change of the
scalar matrix of the field norm.
-/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear
open scoped BigOperators

universe u v

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
variable {σ : E ≃ₐ[F] E} {l : ℕ}

/-- For a cyclic field extension the algebra norm is the product of the powers
of the given generator. -/
theorem IsCyclicAlgebra.norm_eq_prod_powers (h : IsCyclicAlgebra σ l) (x : E) :
    algebraMap F E (Algebra.norm F x) = ∏ i ∈ Finset.range l, (σ ^ i) x := by
  classical
  let : Module.Finite F E := h.1
  let : IsGalois F E := h.isGalois
  let p (i : Fin l) : E ≃ₐ[F] E := σ ^ (i : ℕ)
  have hp : Function.Bijective p := by
    apply (Fintype.bijective_iff_injective_and_card p).mpr
    constructor
    · intro i j hij
      have hi : (i : ℕ) < orderOf σ := h.2.2.2.1.symm ▸ i.isLt
      have hj : (j : ℕ) < orderOf σ := h.2.2.2.1.symm ▸ j.isLt
      exact Fin.ext (pow_injOn_Iio_orderOf hi hj hij)
    · calc
        Fintype.card (Fin l) = l := Fintype.card_fin l
        _ = Module.finrank F E := h.2.1.symm
        _ = Nat.card (E ≃ₐ[F] E) := (IsGalois.card_aut_eq_finrank F E).symm
        _ = Fintype.card (E ≃ₐ[F] E) := Nat.card_eq_fintype_card
  rw [Algebra.norm_eq_prod_automorphisms, Finset.prod_range]
  exact (Fintype.prod_equiv (Equiv.ofBijective p hp) _ _ (fun _ => rfl)).symm

private theorem det_cyclicNorm_scalar (σ : E ≃ₐ[F] E) (l : ℕ) (x : Eˣ) :
    (determinant (cyclicNorm σ l (scalar (n := 1) x)) : E) =
      ∏ i ∈ Finset.range l, (σ ^ i) (x : E) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [cyclicNorm_succ, map_mul, Units.val_mul, ih, Finset.prod_range_succ]
    congr 1
    change ((entrywiseAut (σ ^ l) 1 (scalar x) : GeneralLinear 1 E) :
      Matrix (Fin 1) (Fin 1) E).det = _
    rw [Matrix.det_fin_one, entrywiseAut_apply_apply]
    simp [Matrix.GeneralLinearGroup.coe_scalar]

/-- The rank-one matrix given by a unit is associated with the unit's field norm. -/
theorem IsCyclicAlgebra.isNormAssociated_rankOne (h : IsCyclicAlgebra σ l) (x : Eˣ) :
    IsNormAssociated σ l (scalar (n := 1) x)
      (scalar (n := 1) (Units.map (Algebra.norm F) x)) := by
  refine ⟨1, ?_⟩
  simp only [inv_one, one_mul, mul_one]
  have hinj : Function.Injective (determinant (n := 1) (R := E)) := fun a b hab =>
    (RankinSelberg.scalar_determinant_rankOne a).symm.trans ((congrArg scalar hab).trans
      (RankinSelberg.scalar_determinant_rankOne b))
  apply hinj
  apply Units.ext
  rw [det_cyclicNorm_scalar, ← h.norm_eq_prod_powers]
  change algebraMap F E (Algebra.norm F (x : E)) =
    ((baseChange F E 1 (scalar (Units.map (Algebra.norm F) x)) : GeneralLinear 1 E) :
      Matrix (Fin 1) (Fin 1) E).det
  rw [Matrix.det_fin_one, baseChange_apply_apply]
  simp [Matrix.GeneralLinearGroup.coe_scalar]

end Langlands.BaseChange
