import Langlands.Ngo.ToralCoverFreeProof

/-! # The Weyl inertia group of a root hyperplane -/

set_option autoImplicit false
noncomputable section
open MvPolynomial RootPairing
namespace Langlands.Ngo.ToralWeyl

variable (k : Type*) [Field k] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (P : RootDatum ι X Y)

lemma reflection_sq (i : ι) : weylGroup.ofIdx P i ^ 2 = 1 := by
  rw [sq, mul_eq_one_iff_inv_eq]
  exact Subtype.ext (RootPairing.Equiv.reflection_inv P i)

lemma reflection_ne (i : ι) : weylGroup.ofIdx P i ≠ 1 := by
  intro h
  have he : weylGroup.ofIdx P i • P.root i = -P.root i := P.reflection_apply_self i
  rw [h, one_smul] at he
  let := P.indexNeg
  exact P.ne_neg i (P.root.injective (by simpa using he))

lemma reflection_root (i : ι) : weylGroup.ofIdx P i • toralLinear k (P.root i) =
    -toralLinear k (P.root i) := by
  change toralAction k P _ _ = _
  rw [toralAction_linear, weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
    reflection_apply_self]
  exact map_neg (toralLinearMap k X) _

lemma two_unit (i : ι) (hu : IsUnit (Nat.card P.weylGroup : toralAlgebra k X)) :
    IsUnit (2 : toralAlgebra k X) := by
  have hd := orderOf_dvd_natCard (weylGroup.ofIdx P i)
  rw [orderOf_eq_prime (reflection_sq P i) (reflection_ne P i)] at hd
  exact isUnit_of_dvd_unit (by simpa using (Nat.cast_dvd_cast hd :
    (↑(2 : ℕ) : toralAlgebra k X) ∣ (Nat.card P.weylGroup : toralAlgebra k X))) hu

private lemma fixed_of_small_difference {G S : Type*} [Group G] [CommRing S] [IsDomain S]
    [MulSemiringAction G S] (g : G) (x : S) (hu : IsUnit (Nat.card G : S))
    (h : g • (x - g • x) = x - g • x) : g • x = x := by
  let a := x - g • x
  have he : ∀ n : ℕ, g ^ n • x = x - n • a := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul, ih, smul_sub, smul_comm, show g • a = a from h,
        succ_nsmul]
      unfold a
      abel
  have hn := he (Nat.card G)
  rw [pow_card_eq_one', one_smul, eq_sub_iff_add_eq, add_eq_left, nsmul_eq_mul] at hn
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hn).resolve_left hu.ne_zero)).symm

variable [Module.Free ℤ X] [Module.Finite ℤ X]

lemma inertia_fixed [FaithfulSMul P.weylGroup (toralAlgebra k X)] (i : ι)
    (ha : toralLinear k (P.root i) ≠ 0) (hu : IsUnit (Nat.card P.weylGroup : toralAlgebra k X))
    (g : P.weylGroup) (hg : ∀ x : toralAlgebra k X, toralLinear k (P.root i) ∣ g • x - x)
    (hf : g • toralLinear k (P.root i) = toralLinear k (P.root i)) : g = 1 := by
  apply faithfulSMul_iff.mp (inferInstance : FaithfulSMul P.weylGroup (toralAlgebra k X))
  let B := Module.finBasis ℤ X
  let e := toralCoordinates k B
  have he : e (toralLinear k (P.root i)) ≠ 0 := (map_ne_zero_iff e e.injective).mpr ha
  have hd := (toralLinear_homogeneous B (P.root i)).totalDegree he
  intro x
  induction x using WellFounded.induction (measure (fun t => (e t).totalDegree)).wf with
  | h x ih =>
    obtain ⟨y, hy⟩ := (dvd_sub_comm.mp (hg x))
    by_cases hz : y = 0
    · rw [hz, mul_zero] at hy
      exact (sub_eq_zero.mp hy).symm
    have hle : (e (toralLinear k (P.root i)) * e y).totalDegree ≤ (e x).totalDegree := by
      rw [← map_mul, ← hy, map_sub]
      exact (totalDegree_sub _ _).trans (max_le le_rfl (toralAction_degree B P g x))
    rw [totalDegree_mul_of_isDomain he ((map_ne_zero_iff e e.injective).mpr hz), hd,
      add_comm] at hle
    apply fixed_of_small_difference g x hu
    rw [hy, smul_mul', hf, ih y hle]

lemma inertia [FaithfulSMul P.weylGroup (toralAlgebra k X)] (i : ι)
    (ha : toralLinear k (P.root i) ≠ 0) (hu : IsUnit (Nat.card P.weylGroup : toralAlgebra k X))
    (hs : ∀ j, toralLinear k (P.root i) ∣ toralLinear k (P.root j) →
      i = j ∨ P.root i = -P.root j) (g : P.weylGroup) :
    (∀ x : toralAlgebra k X, toralLinear k (P.root i) ∣ g • x - x) ↔
      g = 1 ∨ g = weylGroup.ofIdx P i := by
  let a := toralLinear k (P.root i)
  have hr : ∀ x : toralAlgebra k X, a ∣ weylGroup.ofIdx P i • x - x :=
    fun x => dvd_sub_comm.mp (root_dvd k P i x)
  constructor
  · intro hg
    have hroot : g • a = toralLinear k (P.root (P.weylGroupToPerm g i)) := by
      change toralAction k P g (toralLinear k (P.root i)) = _
      rw [toralAction_linear, weylGroup_apply_root]
    have hd : a ∣ g • a := (dvd_sub_left (dvd_refl a)).mp (hg a)
    rw [hroot] at hd
    rcases hs _ hd with he | he
    · left
      rw [← he] at hroot
      exact inertia_fixed k P i ha hu g hg hroot
    · right
      have hn : g • a = -a := by
        rw [hroot, neg_eq_iff_eq_neg.mp he.symm]
        exact map_neg (toralLinearMap k X) _
      have hid : weylGroup.ofIdx P i * g = 1 := by
        apply inertia_fixed k P i ha hu
        · intro x
          rw [mul_smul, ← sub_add_sub_cancel (weylGroup.ofIdx P i • g • x) (g • x) x]
          exact dvd_add (hr _) (hg _)
        · change (weylGroup.ofIdx P i * g) • a = a
          rw [mul_smul, hn, smul_neg, show weylGroup.ofIdx P i • a = -a from reflection_root k P i,
            neg_neg]
      exact mul_left_cancel (hid.trans (by rw [← sq, reflection_sq]))
  · rintro (rfl | rfl)
    · simp
    · exact hr

end Langlands.Ngo.ToralWeyl
