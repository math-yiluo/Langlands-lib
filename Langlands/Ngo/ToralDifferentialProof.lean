import Langlands.Ngo.ToralDifferential

/-! # Equivariance and coordinates of the polynomial differential -/

set_option autoImplicit false
noncomputable section
open scoped TensorProduct

universe u v w z

namespace Langlands.Ngo

variable (k : Type u) [Field k] (X : Type w) [AddCommGroup X]

theorem toralFirstOrder_fst (f : toralAlgebra k X) : (toralFirstOrder k X f).fst = f := by
  have h : (TrivSqZeroExt.fstHom k _ _).comp (toralFirstOrder k X) = AlgHom.id k _ := by
    apply toralAlgHom_ext
    intro x
    simp [toralLinear, toralFirstOrder]
  exact AlgHom.congr_fun h f

@[simp] theorem toralDifferential_const (a : k) :
    toralDifferential k X (algebraMap k (toralAlgebra k X) a) = 0 := by
  rw [toralDifferential, AlgHom.commutes]
  rfl

@[simp] theorem toralDifferential_ι (v : k ⊗[ℤ] X) :
    toralDifferential k X (SymmetricAlgebra.ι k _ v) = 1 ⊗ₜ[k] v := by
  simp [toralDifferential, toralFirstOrder]

theorem toralDifferential_add (f h : toralAlgebra k X) :
    toralDifferential k X (f + h) = toralDifferential k X f + toralDifferential k X h := by
  simp only [toralDifferential, map_add, TrivSqZeroExt.snd_add]

theorem toralDifferential_mul (f h : toralAlgebra k X) :
    toralDifferential k X (f * h) = f • toralDifferential k X h + h • toralDifferential k X f := by
  simp only [toralDifferential, map_mul, TrivSqZeroExt.snd_mul, toralFirstOrder_fst,
    op_smul_eq_smul]

variable {X} {ι : Type v} {Y : Type z} [AddCommGroup Y] (P : RootDatum ι X Y)

theorem toralDifferential_action (g : P.weylGroup) (f : toralAlgebra k X) :
    toralFormAction k P g (toralDifferential k X f) = toralDifferential k X (toralAction k P g f) := by
  induction f using SymmetricAlgebra.induction with
  | algebraMap a => rw [AlgHom.commutes, toralDifferential_const, map_zero]
  | ι v =>
    have h : toralAction k P g (SymmetricAlgebra.ι k _ v) =
        SymmetricAlgebra.ι k _ (toralWeightAction k P g v) :=
      SymmetricAlgebra.lift_ι_apply _ _
    rw [h, toralDifferential_ι, toralDifferential_ι, toralFormAction_tmul, map_one]
  | mul a b ha hb =>
    rw [map_mul, toralDifferential_mul, toralDifferential_mul, map_add,
      toralFormAction_smul, toralFormAction_smul, ha, hb]
  | add a b ha hb =>
    rw [map_add, toralDifferential_add, toralDifferential_add, map_add, ha, hb]

open MvPolynomial in
theorem toralDifferential_coordinates {σ : Type*} (L : Module.Basis σ ℤ X)
    (f : toralAlgebra k X) (j : σ) :
    toralCoordinates k L (((L.baseChange k).baseChange (toralAlgebra k X)).repr
      (toralDifferential k X f) j) = pderiv j (toralCoordinates k L f) := by
  classical
  obtain ⟨p, rfl⟩ := (toralCoordinates k L).symm.surjective f
  rw [AlgEquiv.apply_symm_apply]
  have hx (i : σ) : toralDifferential k X ((toralCoordinates k L).symm (MvPolynomial.X i)) =
      ((L.baseChange k).baseChange (toralAlgebra k X)) i := by
    rw [(toralCoordinates k L).symm_apply_eq.mpr (toralCoordinates_linear k L i).symm]
    rw [toralLinear, toralDifferential_ι, Module.Basis.baseChange_apply, Module.Basis.baseChange_apply]
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [pderiv_C, show C a = algebraMap k (MvPolynomial σ k) a from rfl,
      AlgEquiv.commutes, toralDifferential_const, map_zero, Finsupp.zero_apply, map_zero]
  | add p q hp hq =>
    rw [map_add, toralDifferential_add, map_add, Finsupp.add_apply, map_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, toralDifferential_mul, hx, map_add, Finsupp.add_apply, map_add,
      map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
      map_mul, map_mul, hp, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
      Module.Basis.repr_self_apply, pderiv_mul]
    by_cases hij : i = j
    · subst i
      simp only [ite_true, map_one, pderiv_X_self, add_comm, mul_comm]
    · simp only [ite_eq_right hij, map_zero, pderiv_X_of_ne hij, add_comm, mul_comm]

theorem toralDifferential_spec : ToralDifferentialStatement := by
  intro k _ ι X Y _ _ _ _ P F i
  constructor
  · intro g
    rw [ToralGenerators.differential, toralDifferential_action, (F.equiv (MvPolynomial.X i)).property g]
  · exact fun L j => toralDifferential_coordinates k L _ j

end Langlands.Ngo
