import Langlands.Ngo.DeltaCodimension.Cartan
import Langlands.Ngo.ToralJacobianProof

/-! # The split toral quotient in dual lattice coordinates -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Ngo.DeltaCodimension

open Module RootValuation
open scoped TensorProduct

variable (k : Type*) [Field k] {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {n : ℕ} (B : Basis (Fin n) ℤ X)

/-- The linear polynomial of a character has coefficients given by evaluation
on the basis of tangent vectors dual to the extended lattice basis. -/
theorem toralLinear_coordinates (x : X) :
    toralCoordinates k B (toralLinear k x) =
      ∑ j, MvPolynomial.C (cartanBasis k B j (1 ⊗ₜ[ℤ] x)) * MvPolynomial.X j := by
  unfold toralCoordinates toralLinear cartanBasis
  conv_lhs => rw [← (B.baseChange k).sum_repr (1 ⊗ₜ[ℤ] x)]
  simp only [map_sum, map_smul, SymmetricAlgebra.equivMvPolynomial_ι_apply,
    MvPolynomial.smul_eq_C_mul, Basis.dualBasis_apply]

/-- Pullback by the Lie action of `w` agrees with the action of `w⁻¹` on functions. -/
theorem lieAction_pullback (P : RootDatum ι X Y) (w : P.weylGroup) (f : toralAlgebra k X) :
    let T := cartanBasis k B
    MvPolynomial.bind₁ (fun j => ∑ a, MvPolynomial.C
      (T.repr (Local.lieAction k P w (T a)) j) * MvPolynomial.X a) (toralCoordinates k B f) =
    toralCoordinates k B (toralAction k P w⁻¹ f) := by
  intro T
  let S := MvPolynomial.bind₁ (fun j => ∑ a, MvPolynomial.C
    (T.repr (Local.lieAction k P w (T a)) j) * MvPolynomial.X a)
  have h : S.comp (toralCoordinates k B).toAlgHom =
      (toralCoordinates k B).toAlgHom.comp (toralAction k P w⁻¹) := by
    apply SymmetricAlgebra.algHom_ext
    apply (B.baseChange k).ext
    intro j
    rw [Basis.baseChange_apply]
    change S (toralCoordinates k B (toralLinear k (B j))) =
      toralCoordinates k B (toralAction k P w⁻¹ (toralLinear k (B j)))
    rw [toralCoordinates_linear, toralAction_linear, toralLinear_coordinates]
    simp only [S, MvPolynomial.bind₁_X_right, T, cartanBasis, Basis.dualBasis_repr,
      Basis.baseChange_apply, Local.lieAction_apply]
  exact DFunLike.congr_fun h f

/-- The discriminant in Cartan coordinates uses every root differential. -/
theorem rootDiscriminant_coordinates [Fintype ι] (P : RootDatum ι X Y) :
    toralCoordinates k B (rootDiscriminant k P).val =
      ∏ i, formPolynomial (cartanBasis k B) (rootForm k P i) := by
  rw [rootDiscriminant_val, map_prod]
  exact Finset.prod_congr rfl fun i _ => toralLinear_coordinates k B (P.root i)

/-- The basic invariant polynomials, the root product and the Jacobian square
in the dual basis of the split toral Lie algebra. -/
theorem cartanCoordinates : CartanCoordinatesStatement := by
  intro k ι X Y _ _ _ _ _ _ _ _ P _ b hk F B T D
  have hD := rootDiscriminant_coordinates k B P
  refine ⟨?_, hD, ?_⟩
  · intro w i
    unfold ToralGenerators.polynomial
    rw [lieAction_pullback, (F.equiv (MvPolynomial.X i)).property w⁻¹]
  · obtain ⟨c, hc⟩ := toralJacobian k ι X Y P b hk F B
    rw [hD] at hc
    exact ⟨c, hc⟩

end Langlands.Ngo.DeltaCodimension
