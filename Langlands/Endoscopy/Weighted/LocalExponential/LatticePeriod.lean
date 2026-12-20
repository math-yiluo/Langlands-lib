import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Tower
import Mathlib.RingTheory.Flat.Basic
import Mathlib.GroupTheory.OrderOfElement

/-! # Cyclotomic periods on a finite rank lattice -/

noncomputable section

open Polynomial
open scoped TensorProduct

namespace Langlands.Endoscopy.Weighted.LocalExp

variable {M : Type*} [AddCommGroup M] [Module.Free ℤ M]

private theorem rationalize_ne_zero {x : M} (hx : x ≠ 0) :
    (1 : ℚ) ⊗ₜ[ℤ] x ≠ 0 := by
  have h : Function.Injective (Algebra.linearMap ℤ ℚ) := Int.cast_injective
  have hi := Module.Flat.rTensor_preserves_injective_linearMap (M := M) _ h
  intro he
  apply hx
  apply (TensorProduct.lid ℤ M).symm.injective
  apply hi
  simpa using he

variable [Module.Finite ℤ M]

theorem totient_le_of_cyclotomic {m : ℕ} (hm : 0 < m)
    (f : Module.End ℤ M) {x : M} (hx : x ≠ 0)
    (h : (aeval f (cyclotomic m ℤ)) x = 0) :
    m.totient ≤ Module.finrank ℤ M := by
  let g := Module.End.baseChangeHom ℤ ℚ M f
  have hg : (aeval g (cyclotomic m ℚ)) ((1 : ℚ) ⊗ₜ[ℤ] x) = 0 := by
    rw [← map_cyclotomic_int m ℚ, show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl,
      aeval_map_algebraMap]
    unfold g
    rw [aeval_algHom_apply]
    change (aeval f (cyclotomic m ℤ)).baseChange ℚ _ = _
    rw [LinearMap.baseChange_tmul, h, TensorProduct.tmul_zero]
  have hd : cyclotomic m ℚ ∣ g.charpoly := by
    by_contra hn
    obtain ⟨a,b,hab⟩ := (cyclotomic.irreducible_rat hm).coprime_iff_not_dvd.mpr hn
    have he := congrArg (fun p : ℚ[X] => aeval g p ((1 : ℚ) ⊗ₜ[ℤ] x)) hab
    simp only [map_add, map_mul, map_one, LinearMap.add_apply, Module.End.mul_apply,
      hg, LinearMap.aeval_self_charpoly, LinearMap.zero_apply, map_zero, zero_add,
      Module.End.one_apply] at he
    exact rationalize_ne_zero hx he.symm
  simpa only [natDegree_cyclotomic, LinearMap.charpoly_natDegree, Module.finrank_baseChange]
    using natDegree_le_of_dvd hd g.charpoly_monic.ne_zero

theorem coprime_orderOf_lattice {p : ℕ} [Fact p.Prime] (hp : Module.finrank ℤ M < p.totient)
    (f : Module.End ℤ M) (hf : IsOfFinOrder f) : p.Coprime (orderOf f) := by
  have hprime := (Fact.out : p.Prime)
  apply hprime.coprime_iff_not_dvd.mpr
  intro hd
  let g := f ^ (orderOf f / p)
  have ho : orderOf g = p := orderOf_pow_orderOf_div hf.orderOf_pos.ne' hd
  have hg : g ≠ 1 := by
    intro he
    exact hprime.ne_one (ho.symm.trans (by rw [he, orderOf_one]))
  obtain ⟨x,hx⟩ := Function.ne_iff.mp (show (⇑g) ≠ (⇑(1 : Module.End ℤ M)) from
    fun h => hg (LinearMap.ext fun y => congrFun h y))
  apply hp.not_ge
  refine totient_le_of_cyclotomic hprime.pos g (x := (g - 1) x) (sub_ne_zero.mpr hx) ?_
  have h := congrArg (aeval g) (cyclotomic_prime_mul_X_sub_one ℤ p)
  rw [map_mul, map_sub, aeval_X, map_one, map_sub, map_pow, aeval_X, map_one,
    ← ho, pow_orderOf_eq_one, sub_self] at h
  rw [← Module.End.mul_apply]
  rw [ho] at h
  rw [h, LinearMap.zero_apply]

section Period

variable (U V : AddSubgroup M) (f : Module.End ℤ M)

omit [Module.Finite ℤ M] [Module.Free ℤ M] in
private theorem stable_pow (hf : ∀ x ∈ U, f x ∈ U) (n : ℕ) (x : M) (hx : x ∈ U) :
    (f ^ n) x ∈ U := by
  induction n with
  | zero => simpa
  | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact hf _ ih

omit [Module.Finite ℤ M] [Module.Free ℤ M] in
private theorem orbit_sum_mem (hf : ∀ x ∈ V, f x ∈ V) (n : ℕ) (x : M)
    (hx : f x - x ∈ V) (hs : ∑ i ∈ Finset.range n, (f ^ i) x ∈ V) :
    n • x ∈ V := by
  have h (i : ℕ) : (f ^ i) x - x ∈ V := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', Module.End.mul_apply]
      simpa only [map_sub, sub_add_sub_cancel] using V.add_mem (hf _ ih) hx
  have he := V.sum_mem (t := Finset.range n) (fun i _ => h i)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range] at he
  simpa only [sub_sub_cancel] using V.sub_mem hs he

omit [Module.Finite ℤ M] [Module.Free ℤ M] in
private theorem orbit_sum_fixed (n : ℕ) (x : M) (hx : (f ^ n) x = x) :
    f (∑ i ∈ Finset.range n, (f ^ i) x) = ∑ i ∈ Finset.range n, (f ^ i) x := by
  have h := Finset.sum_range_succ' (fun i => (f ^ i) x) n
  rw [Finset.sum_range_succ, hx, pow_zero, Module.End.one_apply] at h
  rw [map_sum]
  simpa only [pow_succ', Module.End.mul_apply] using (add_right_cancel h).symm

/-- If two invariant subgroups differ and the smaller one is saturated inside
the larger for divisors of the order of `f`, their difference already contains
a vector with period of totient at most the lattice rank. -/
theorem exists_short_period (hf : IsOfFinOrder f)
    (hu : ∀ x ∈ U, f x ∈ U) (hv : ∀ x ∈ V, f x ∈ V)
    (hs : ∀ k, k ∣ orderOf f → ∀ x ∈ U, k • x ∈ V → x ∈ V)
    (hne : ¬ U ≤ V) :
    ∃ (m : ℕ), 0 < m ∧ m.totient ≤ Module.finrank ℤ M ∧
      ∃ y ∈ U, y ∉ V ∧ (f ^ m) y = y := by
  classical
  have hex : ∃ m : ℕ, 0 < m ∧ m ∣ orderOf f ∧ ∃ y ∈ U, y ∉ V ∧ (f ^ m) y = y := by
    obtain ⟨y,hy,hny⟩ := Set.not_subset.mp hne
    exact ⟨_, hf.orderOf_pos, dvd_refl _, y, hy, hny, by rw [pow_orderOf_eq_one]; rfl⟩
  let m := Nat.find hex
  obtain ⟨hm,hd,y,hy,hny,hfy⟩ := Nat.find_spec hex
  change 0 < m at hm
  change m ∣ orderOf f at hd
  change (f ^ m) y = y at hfy
  refine ⟨m,hm,?_,y,hy,hny,hfy⟩
  have step (d : ℕ) (hd' : d ∈ m.properDivisors) (z : M)
      (hz : z ∈ U) (hnz : z ∉ V) (hfz : (f ^ m) z = z) :
      (f ^ d) z - z ∉ V := by
    obtain ⟨hdm,hdlt⟩ := Nat.mem_properDivisors.mp hd'
    let k := m / d
    have he : d * k = m := Nat.mul_div_cancel' hdm
    have hk : k ∣ orderOf f := dvd_trans ⟨d, by rw [mul_comm, he]⟩ hd
    let w := ∑ i ∈ Finset.range k, ((f ^ d) ^ i) z
    have hw : w ∈ U := U.sum_mem fun i _ => stable_pow U (f ^ d) (stable_pow U f hu d) i z hz
    have hw' : (f ^ d) w = w :=
      orbit_sum_fixed _ _ _ (by rw [← pow_mul, he, hfz])
    have hwv : w ∈ V := by
      by_contra hwv
      exact Nat.find_min hex hdlt
        ⟨Nat.pos_of_dvd_of_pos hdm hm, hdm.trans hd, w, hw, hwv, hw'⟩
    exact fun h => hnz (hs k hk z hz (orbit_sum_mem V (f ^ d) (stable_pow V f hv d) k z h hwv))
  let P : Finset ℕ → ℤ[X] := fun S => ∏ d ∈ S, (X ^ d - 1)
  have aux (S : Finset ℕ) (hS : S ⊆ m.properDivisors) :
      (aeval f (P S)) y ∈ U ∧ (aeval f (P S)) y ∉ V ∧
      (f ^ m) ((aeval f (P S)) y) = (aeval f (P S)) y := by
    induction S using Finset.induction_on with
    | empty => simpa [P] using And.intro hy (And.intro hny hfy)
    | @insert d S hdS ih =>
      obtain ⟨hds,hss⟩ := Finset.insert_subset_iff.mp hS
      obtain ⟨hz,hnz,hfz⟩ := ih hss
      rw [show P (insert d S) = (X ^ d - 1) * P S from Finset.prod_insert hdS,
        map_mul, Module.End.mul_apply, map_sub, map_pow, aeval_X, map_one,
        LinearMap.sub_apply, Module.End.one_apply]
      refine ⟨U.sub_mem (stable_pow U f hu d _ hz) hz, step d hds _ hz hnz hfz, ?_⟩
      rw [map_sub, ← Module.End.mul_apply, ← pow_add, add_comm m d, pow_add,
        Module.End.mul_apply, hfz]
  obtain ⟨_,hnz,_⟩ := aux m.properDivisors (Finset.Subset.refl _)
  refine totient_le_of_cyclotomic hm f (x := (aeval f (P m.properDivisors)) y)
    (fun h => hnz (h.symm ▸ V.zero_mem)) ?_
  have hdvd : (X ^ m - 1 : ℤ[X]) ∣ cyclotomic m ℤ * P m.properDivisors := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hm, ← Nat.cons_self_properDivisors hm.ne',
      Finset.prod_cons]
    exact mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_dvd _ _ fun d _ =>
      cyclotomic.dvd_X_pow_sub_one d ℤ)
  obtain ⟨Q,hQ⟩ := hdvd
  rw [← Module.End.mul_apply, ← map_mul, hQ, mul_comm, map_mul, Module.End.mul_apply,
    map_sub, map_pow, aeval_X, map_one, LinearMap.sub_apply, Module.End.one_apply,
    hfy, sub_self, map_zero]

end Period

end Langlands.Endoscopy.Weighted.LocalExp
