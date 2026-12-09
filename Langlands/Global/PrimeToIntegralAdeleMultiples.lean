import Langlands.Global.PrimeToRationalProfiniteIntegerComparison
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Topology.Algebra.Group.Units

/-! # Integral multiples as neighborhoods in the away finite adeles -/

noncomputable section

open Filter Topology
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Global

/-- The `m`-multiples of the integral finite adeles away from `p`. -/
def primeToIntegralAdeleMultiples (p m : ℕ) : Set (PrimeToFiniteAdeles p) :=
  (m • ·) '' (primeToIntegralFiniteAdeles p : Set (PrimeToFiniteAdeles p))

theorem isOpen_primeToIntegralAdeleMultiples (p m : ℕ) (hm : m ≠ 0) :
    IsOpen (primeToIntegralAdeleMultiples p m) := by
  let R := PrimeToFiniteAdeles p
  let u : Rˣ := Units.map (algebraMap ℚ R).toMonoidHom
    (Units.mk0 (m : ℚ) (Nat.cast_ne_zero.mpr hm))
  have hu (x : R) : u • x = m • x := by
    change (algebraMap ℚ R (m : ℚ)) * x = _
    rw [map_natCast, nsmul_eq_mul]
  have ho := (Homeomorph.smul u).isOpenMap _ (isOpen_primeToIntegralFiniteAdeles p)
  change IsOpen ((fun x : R => u • x) '' (primeToIntegralFiniteAdeles p : Set R)) at ho
  simpa only [primeToIntegralAdeleMultiples, hu] using ho

/-- Integral multiples with a prime-to-`p` index are cofinal at zero in the away
finite adeles. -/
theorem exists_primeToIntegralAdeleMultiples_subset {p : ℕ}
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    {U : Set (PrimeToFiniteAdeles p)} (hU : U ∈ 𝓝 0) :
    ∃ m : PrimeToModulus p, primeToIntegralAdeleMultiples p m.val.val ⊆ U := by
  classical
  let e := hAway.choose
  have hc : Continuous (fun x : PrimeToProfiniteIntegerRing p => (e x : PrimeToFiniteAdeles p)) :=
    continuous_subtype_val.comp hAway.choose_spec.1
  have he0 : (e 0 : PrimeToFiniteAdeles p) = 0 := by rw [map_zero]; rfl
  have hpre :
      (fun x : PrimeToProfiniteIntegerRing p => (e x : PrimeToFiniteAdeles p)) ⁻¹' U ∈ 𝓝 0 :=
    hc.continuousAt.preimage_mem_nhds (he0.symm ▸ hU)
  rw [show 𝓝 (0 : PrimeToProfiniteIntegerRing p) =
    Filter.comap (fun x : PrimeToProfiniteIntegerRing p => x.val) (𝓝 0) from
      nhds_subtype_eq_comap] at hpre
  obtain ⟨W, hW, hWU⟩ := Filter.mem_comap.mp hpre
  rw [nhds_pi, Filter.mem_pi] at hW
  obtain ⟨I, hI, V, hV, hVW⟩ := hW
  let k := ∏ i ∈ hI.toFinset, i.val.val
  have hk : 0 < k := Finset.prod_pos (fun i _ => i.val.property)
  have hkp : k.Coprime p := Nat.Coprime.prod_left (fun i _ => i.property)
  refine ⟨⟨⟨k, hk⟩, hkp⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  let r : primeToIntegralFiniteAdeles p := ⟨x, hx⟩
  let a : PrimeToProfiniteIntegerRing p := (k : PrimeToProfiniteIntegerRing p) * e.symm r
  have ha : a.val ∈ I.pi V := by
    intro i hi
    have hz : (k : ZMod i.val.val) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
      (Finset.dvd_prod_of_mem (fun i : PrimeToModulus p => i.val.val) (hI.mem_toFinset.mpr hi))
    change PrimeToProfiniteIntegerRing.reduction i a ∈ V i
    have hr : PrimeToProfiniteIntegerRing.reduction i a = 0 := by
      simp only [a, map_mul, map_natCast, hz, zero_mul]
    rw [hr]
    exact mem_of_mem_nhds (hV i)
  have hmem : (e a : PrimeToFiniteAdeles p) ∈ U := hWU (hVW ha)
  have hra : (e a : PrimeToFiniteAdeles p) = k • x := by
    change ((e ((k : PrimeToProfiniteIntegerRing p) * e.symm r) : primeToIntegralFiniteAdeles p) :
      PrimeToFiniteAdeles p) = _
    rw [map_mul, map_natCast, e.apply_symm_apply]
    change (primeToIntegralFiniteAdeles p).subtype ((k : primeToIntegralFiniteAdeles p) * r) = _
    rw [map_mul, map_natCast, nsmul_eq_mul]
    rfl
  change k • x ∈ U
  exact hra ▸ hmem

#print axioms isOpen_primeToIntegralAdeleMultiples
#print axioms exists_primeToIntegralAdeleMultiples_subset

end Langlands.Global
