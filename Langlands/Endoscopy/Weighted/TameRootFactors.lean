import Langlands.Ngo.ToralInertia
import Langlands.Ngo.ToralRootPrimeProof

/-! # Prime root factors when the Weyl order is a unit -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Ngo RootPairing
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000

variable (k : Type*) [Field k] {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (P : RootDatum ι X Y)

/-- The prime factors of the toral root product, with their only repetitions. -/
structure RootFactors : Prop where
  prime (i : ι) : Prime (toralLinear k (P.root i))
  divides (i j : ι) : toralLinear k (P.root i) ∣ toralLinear k (P.root j) ↔
    i = j ∨ P.root i = -P.root j

namespace RootFactors

private theorem three_dvd (i j : ι) (h : P.coxeterWeight i j = 1) :
    3 ∣ Nat.card P.weylGroup := by
  let g := weylGroup.ofIdx P i * weylGroup.ofIdx P j
  have hn : g ≠ 1 := by
    intro he
    have hh := congrArg (fun w : P.weylGroup => P.coroot' i (w • P.root i)) he
    change P.coroot' i (P.reflection i (P.reflection j (P.root i))) = P.coroot' i (P.root i) at hh
    simp only [reflection_apply, map_sub, map_smul, root_coroot'_eq_pairing, pairing_same,
      smul_eq_mul] at hh
    unfold coxeterWeight at h
    nlinarith
  have hp : g ^ 3 = 1 := by
    apply Subtype.ext
    apply RootPairing.Equiv.weightHom_injective P
    ext x
    change P.reflection i (P.reflection j (P.reflection i (P.reflection j
      (P.reflection i (P.reflection j x))))) = x
    unfold coxeterWeight at h
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      simp only [reflection_apply, map_sub, map_smul, root_coroot'_eq_pairing, pairing_same,
        ha, hb] <;> module
  have hd := orderOf_dvd_natCard g
  rwa [orderOf_eq_prime hp hn] at hd

variable {k P}

theorem two_ne_zero (hw : IsUnit (Nat.card P.weylGroup : k)) (i : ι) : (2 : k) ≠ 0 := by
  have hd := orderOf_dvd_natCard (weylGroup.ofIdx P i)
  rw [orderOf_eq_prime (ToralWeyl.reflection_sq P i) (ToralWeyl.reflection_ne P i)] at hd
  exact (isUnit_of_dvd_unit (by simpa using (Nat.cast_dvd_cast hd :
    (↑(2 : ℕ) : k) ∣ (Nat.card P.weylGroup : k))) hw).ne_zero

private theorem det_ne_zero [Finite ι] [Module.Free ℤ X]
    (hw : IsUnit (Nat.card P.weylGroup : k)) (i j : ι)
    (hli : LinearIndependent ℤ ![P.root i, P.root j]) :
    (4 : k) - (P.coxeterWeight i j : k) ≠ 0 := by
  have hne := (P.linearIndependent_iff_coxeterWeightIn_ne_four ℤ).mp hli
  have hm := P.coxeterWeightIn_mem_set_of_isCrystallographic i j
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  have hc : P.coxeterWeightIn ℤ i j = P.coxeterWeight i j := P.algebraMap_coxeterWeightIn ℤ i j
  rw [hc] at hm hne
  have h2 := two_ne_zero hw i
  rcases hm with h|h|h|h|h
  · rw [h, Int.cast_zero, sub_zero, show (4 : k) = 2 * 2 by ring]
    exact mul_ne_zero h2 h2
  · have hd := three_dvd P i j h
    rw [h, Int.cast_one, show (4 : k) - 1 = 3 by ring]
    exact (isUnit_of_dvd_unit (by simpa using (Nat.cast_dvd_cast hd :
      (↑(3 : ℕ) : k) ∣ (Nat.card P.weylGroup : k))) hw).ne_zero
  · rw [h, Int.cast_ofNat, show (4 : k) - 2 = 2 by ring]
    exact h2
  · rw [h, Int.cast_ofNat, show (4 : k) - 3 = 1 by ring]
    exact one_ne_zero
  · exact (hne h).elim

private def evaluate (k : Type*) [Field k] (P : RootDatum ι X Y) (i : ι) :
    (k ⊗[ℤ] X) →ₗ[k] k :=
  ((Int.castAddHom k).toIntLinearMap.comp (P.toLinearMap.flip (P.coroot i))).liftBaseChange k

private theorem evaluate_root (i j : ι) :
    evaluate k P i (1 ⊗ₜ[ℤ] P.root j) = (P.pairing j i : k) := by
  rw [evaluate, LinearMap.liftBaseChange_one_tmul, LinearMap.comp_apply, P.coroot_root_eq_pairing]
  rfl

theorem of_unit [Finite ι] [Module.Free ℤ X] [P.IsReduced]
    (hw : IsUnit (Nat.card P.weylGroup : k)) : RootFactors k P := by
  constructor
  · intro i
    have he : evaluate k P i (1 ⊗ₜ[ℤ] P.root i) ≠ 0 := by
      rw [evaluate_root, P.pairing_same, Int.cast_ofNat]
      exact two_ne_zero hw i
    obtain ⟨_, B, a, ha, _⟩ := exists_basis_of_pairing_ne_zero he
    rw [toralLinear, ha, ← MulEquiv.prime_iff (SymmetricAlgebra.equivMvPolynomial B),
      SymmetricAlgebra.equivMvPolynomial_ι_apply]
    exact MvPolynomial.X_prime
  intro i j
  constructor
  · intro hd
    suffices h : P.root i = P.root j ∨ P.root i = -P.root j from
      h.imp_left (fun e => P.root.injective e)
    apply RootPairing.IsReduced.eq_or_eq_neg (P := P)
    intro hli
    let f := SymmetricAlgebra.lift ((2 : k) • evaluate k P j - (P.pairing i j : k) • evaluate k P i)
    have hz : f (toralLinear k (P.root i)) = 0 := by
      simp only [f, toralLinear, SymmetricAlgebra.lift_ι_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, evaluate_root, P.pairing_same, Int.cast_ofNat]
      ring
    have he := map_dvd f hd
    rw [hz, zero_dvd_iff] at he
    apply det_ne_zero hw i j hli
    rw [coxeterWeight, Int.cast_mul, show (4 : k) = 2 * 2 by ring]
    simpa only [f, toralLinear, SymmetricAlgebra.lift_ι_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, evaluate_root, P.pairing_same, Int.cast_ofNat] using he
  · rintro (rfl | h)
    · exact dvd_refl _
    · rw [h, show toralLinear k (-P.root j) = -toralLinear k (P.root j) from
        map_neg (toralLinearMap k X) _, neg_dvd]

end RootFactors
end Langlands.Endoscopy.Weighted
