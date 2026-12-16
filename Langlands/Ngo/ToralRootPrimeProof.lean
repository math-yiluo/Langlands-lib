import Langlands.Ngo.ToralRootPrime
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.Prime.Lemmas

/-! # Primality and separation of root forms in good characteristic -/

set_option autoImplicit false
noncomputable section

open scoped TensorProduct

universe u v w z

namespace Langlands.Ngo

section

variable {k : Type u} [Field k] {ι : Type v} [Finite ι] {X : Type w} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} {b : P.Base}

/-- In the presence of a root, the characteristic bound separates the integers from 0 to 4. -/
private lemma small_cast_ne (hk : GoodCharacteristic k b) (i : ι) (m : ℤ)
    (hm : 0 < m) (hm' : m ≤ 4) : (m : k) ≠ 0 := by
  let : Nonempty ι := ⟨i⟩
  have hbound : 2 ≤ coxeterBound b := by
    obtain ⟨j, hj⟩ := b.support_nonempty
    unfold coxeterBound
    let := Fintype.ofFinite ι
    have h := Finset.le_sup (f := fun i => (b.height i + 1).toNat) (Finset.mem_univ j)
    rw [b.height_one_of_mem_support hj] at h
    exact h
  rw [← Int.toNat_of_nonneg hm.le, Int.cast_natCast]
  intro hz
  have hd := (CharP.cast_eq_zero_iff k (ringChar k) _).mp hz
  rcases hk with hk | hk
  · rw [hk, zero_dvd_iff] at hd
    omega
  · have := Nat.le_of_dvd (show 0 < m.toNat by omega) hd
    omega

/-- With at least one root, the standing characteristic hypothesis excludes characteristic two. -/
lemma GoodCharacteristic.two_ne_zero (hk : GoodCharacteristic k b) (i : ι) : (2 : k) ≠ 0 := by
  simpa only [Int.cast_ofNat] using small_cast_ne hk i 2 (by decide) (by decide)

/-- Extend a coroot functional to the scalar extension of the character lattice. -/
private def evalCoroot (k : Type u) [Field k] (P : RootDatum ι X Y) (i : ι) :
    (k ⊗[ℤ] X) →ₗ[k] k :=
  ((Int.castAddHom k).toIntLinearMap.comp (P.toLinearMap.flip (P.coroot i))).liftBaseChange k

omit [Finite ι] in
private lemma evalCoroot_root (i j : ι) :
    evalCoroot k P i (1 ⊗ₜ[ℤ] P.root j) = (P.pairing j i : k) := by
  rw [evalCoroot, LinearMap.liftBaseChange_one_tmul, LinearMap.comp_apply,
    P.coroot_root_eq_pairing]
  rfl

private lemma prime_root_form (hk : GoodCharacteristic k b) (i : ι) :
    Prime (toralLinear k (P.root i)) := by
  have h : evalCoroot k P i (1 ⊗ₜ[ℤ] P.root i) ≠ 0 := by
    rw [evalCoroot_root, P.pairing_same, Int.cast_ofNat]
    exact hk.two_ne_zero i
  obtain ⟨_, B, a, ha, _⟩ := exists_basis_of_pairing_ne_zero h
  rw [toralLinear, ha, ← MulEquiv.prime_iff (SymmetricAlgebra.equivMvPolynomial B),
    SymmetricAlgebra.equivMvPolynomial_ι_apply]
  exact MvPolynomial.X_prime

private lemma root_form_dvd [Module.Free ℤ X] [P.IsReduced] (hk : GoodCharacteristic k b) (i j : ι)
    (h : toralLinear k (P.root i) ∣ toralLinear k (P.root j)) :
    P.root i = P.root j ∨ P.root i = -P.root j := by
  apply RootPairing.IsReduced.eq_or_eq_neg (P := P)
  intro hli
  have hne := (P.linearIndependent_iff_coxeterWeightIn_ne_four ℤ).mp hli
  have hmem := P.coxeterWeightIn_mem_set_of_isCrystallographic i j
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  have hdet := small_cast_ne hk i (4 - P.coxeterWeightIn ℤ i j) (by omega) (by omega)
  let f := SymmetricAlgebra.lift ((2 : k) • evalCoroot k P j -
    (P.pairing i j : k) • evalCoroot k P i)
  have hi : f (toralLinear k (P.root i)) = 0 := by
    simp only [f, toralLinear, SymmetricAlgebra.lift_ι_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, evalCoroot_root, P.pairing_same, Int.cast_ofNat]
    ring
  have hj := map_dvd f h
  rw [hi, zero_dvd_iff] at hj
  have hc : P.coxeterWeightIn ℤ i j = P.coxeterWeight i j :=
    P.algebraMap_coxeterWeightIn ℤ i j
  apply hdet
  rw [hc, RootPairing.coxeterWeight, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  simp only [f, toralLinear, SymmetricAlgebra.lift_ι_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, evalCoroot_root, P.pairing_same, Int.cast_ofNat] at hj
  rw [← show (2 : k) * 2 = 4 by norm_num]
  exact hj

end

/-- The prime factors of the discriminant upstairs coincide only for equal or opposite roots. -/
theorem toralRootPrime : ToralRootPrimeStatement.{u,v,w,z} := by
  intro k _ ι _ X Y _ _ _ _ _ _ P _ b hk
  refine ⟨prime_root_form hk, fun i j => ⟨fun h => ?_, ?_⟩⟩
  · exact (root_form_dvd hk i j h).imp_left (fun h => P.root.injective h)
  · rintro (rfl | h)
    · exact dvd_refl _
    · rw [h, toralLinear, TensorProduct.tmul_neg, map_neg, neg_dvd]
      exact dvd_refl _

end Langlands.Ngo
