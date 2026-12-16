import Langlands.Ngo.ToralOrbitSum
import Langlands.Ngo.ToralWeylFree
import Langlands.Ngo.GoodCharacteristicProof

set_option autoImplicit false
noncomputable section

universe u v w z
namespace Langlands.Ngo

/-- Every nonidentity Weyl element fixes a subscheme of a root hyperplane. -/
theorem toralWeylFree : ToralWeylFreeStatement.{u,v,w,z} := by
  intro k _ ι _ X Y _ _ _ _ _ _ P _ b hk g hg
  obtain ⟨i, hi⟩ := exists_root_sum_pow_smul_eq_zero P g hg
  refine ⟨i, ?_⟩
  let I := Ideal.span (Set.range fun a : toralAlgebra k X => toralAction k P g a - a)
  let q := Ideal.Quotient.mk I
  let L : X →+ toralAlgebra k X := (SymmetricAlgebra.ι k _).toAddMonoidHom.comp
    (TensorProduct.mk ℤ k X 1).toAddMonoidHom
  have hinv (x : X) : q (L (g • x)) = q (L x) := by
    change q (toralLinear k (g • x)) = q (toralLinear k x)
    rw [← toralAction_linear, ← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨_, rfl⟩)
  have hpow (n : ℕ) : q (L (g ^ n • P.root i)) = q (L (P.root i)) := by
    induction n with
    | zero => rw [pow_zero, one_smul]
    | succ n ih => rw [pow_succ', mul_smul, hinv, ih]
  have hsum := congrArg (fun x => q (L x)) hi
  simp only [map_sum, map_zero, hpow, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hu : IsUnit (orderOf g : k) := by
    apply isUnit_of_dvd_unit _ (weylOrderUnit k ι X Y P b hk).2
    exact map_dvd (Nat.castRingHom k) (orderOf_dvd_natCard g)
  have hu' : IsUnit (orderOf g : toralAlgebra k X ⧸ I) := by
    simpa using (hu.map (algebraMap k (toralAlgebra k X))).map q
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact hu'.mul_right_inj.mp (hsum.trans (mul_zero _).symm)

end Langlands.Ngo
