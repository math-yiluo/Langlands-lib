import Langlands.Ngo.ToralJacobianBounds
import Langlands.Ngo.ToralDifferentialProof
import Langlands.Ngo.ToralFormDiscriminantProof
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # The square of the toral Jacobian -/

set_option autoImplicit false
noncomputable section
open MvPolynomial RootPairing
universe u v w z
namespace Langlands.Ngo
open ToralWeyl

private lemma root_sq_dvd (k : Type*) [Field k] {ι X Y : Type*} [Finite ι]
    [AddCommGroup X] [AddCommGroup Y] (P : RootDatum ι X Y) (i : ι) :
    toralLinear k (P.root i) ^ 2 ∣ (rootDiscriminant k P).val := by
  classical
  let := Fintype.ofFinite ι
  let := P.indexNeg
  rw [rootDiscriminant_val]
  apply dvd_trans _ (Finset.prod_dvd_prod_of_subset {i, -i} Finset.univ
    (fun j => toralLinear k (P.root j)) (Finset.subset_univ _))
  rw [Finset.prod_pair (P.ne_neg i), sq]
  apply mul_dvd_mul dvd_rfl
  have he : P.root (-i) = -P.root i := by simp
  rw [he, ← toralLinearMap_apply (-P.root i), map_neg]
  exact dvd_neg.mpr dvd_rfl

private lemma no_extra_factor {S : Type*} [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S]
    {ι : Type*} (a : ι → S) (J D q : S) (he : J ^ 2 = D * q)
    (ha : ∀ i, Prime (a i)) (hd : ∀ i, a i ^ 2 ∣ D)
    (hr : ∀ I : Ideal S, I.IsPrime → (∀ i, a i ∉ I) → J ∉ I)
    (hs : ∀ i, ¬ a i ^ 2 ∣ J) : IsUnit q := by
  have hn : J ≠ 0 := by
    simpa using hr ⊥ inferInstance (by simpa using fun i => (ha i).ne_zero)
  have hq : q ≠ 0 := fun h => pow_ne_zero 2 hn (by rw [he, h, mul_zero])
  by_contra hu
  obtain ⟨p, hp, hpq⟩ := WfDvdMonoid.exists_irreducible_factor hu hq
  have hprime := hp.prime
  have hpJ : p ∣ J := hprime.dvd_of_dvd_pow (n := 2) (by rw [he]; exact dvd_mul_of_dvd_right hpq D)
  obtain ⟨i, hi⟩ := not_forall.mp (mt (hr _ (Ideal.isPrime_span_singleton_of_prime hprime))
    (not_not.mpr (Ideal.mem_span_singleton.mpr hpJ)))
  have hai : a i ∣ p := hp.dvd_symm (ha i).irreducible (Ideal.mem_span_singleton.mp (not_not.mp hi))
  obtain ⟨d, hd'⟩ := hd i
  obtain ⟨x, hx⟩ := hai.trans hpJ
  have hx2 : x ^ 2 = d * q := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (ha i).ne_zero)
    rw [← mul_pow, ← hx, he, hd', mul_assoc]
  have had : a i ∣ x := (ha i).dvd_of_dvd_pow (n := 2) (by
    rw [hx2]; exact dvd_mul_of_dvd_right (hai.trans hpq) d)
  exact hs i (by rw [hx, sq]; exact mul_dvd_mul dvd_rfl had)

theorem toralJacobian_of (order : WeylOrderUnitStatement.{u,v,w,z})
    (prime : ToralRootPrimeStatement.{u,v,w,z}) (free : ToralWeylFreeStatement.{u,v,w,z})
    (diff : ToralDifferentialStatement.{u,v,w,z}) (disc : ToralFormDiscriminantStatement.{u,v,w,z}) :
    ToralJacobianStatement.{u,v,w,z} := by
  intro k _ ι _ X Y _ _ _ _ _ _ P _ b h F B
  let e := toralCoordinates k B
  have hd := diff k ι X Y P F
  have hr : toralFormRows k B F.differential = rows B F := by
    ext i j : 1
    exact e.eq_symm_apply.mpr ((hd i).2 B j)
  have hh := disc k ι X Y P b h _ B F.differential (fun i => (hd i).1)
  rw [hr] at hh
  obtain ⟨q, hq⟩ := hh
  obtain ⟨hf, hu⟩ := order k ι X Y P b h
  obtain ⟨ha, hs⟩ := prime k ι X Y P b h
  have hw := free k ι X Y P b h
  have hunit : IsUnit (Nat.card P.weylGroup : toralAlgebra k X) := by
    simpa using hu.map (algebraMap k (toralAlgebra k X))
  let := faithful k P (fun i => (ha i).ne_zero) hw
  let := e.symm.toMulEquiv.uniqueFactorizationMonoid inferInstance
  have hqu := no_extra_factor _ _ _ q hq ha (root_sq_dvd k P)
    (fun I _ => regular B F I hw) (fun i => simple B F i (ha i) hunit (fun j => (hs i j).mp))
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp (hqu.map e)
  refine ⟨c, ?_⟩
  rw [← rows_det, ← map_pow, hq, map_mul, mul_comm, hc]

/-- The squared Jacobian of any homogeneous presentation is a nonzero
scalar multiple of the product over all roots, in every lattice basis. -/
theorem toralJacobian : ToralJacobianStatement.{u,v,w,z} :=
  toralJacobian_of weylOrderUnit toralRootPrime toralWeylFree
    toralDifferential_spec toralFormDiscriminant

end Langlands.Ngo
