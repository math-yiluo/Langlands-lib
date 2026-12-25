import Langlands.Stabilization.Descent.ComponentLift

/-! # Killing the global and local component obstructions by powers -/

namespace Langlands.Stabilization.Descent

/-- The lifting argument for MW VI.6.10 (27) and its analogue after (29). -/
theorem componentLift : ComponentLiftStatement := by
  intro V _ c hsurj hglobal hlocal hroot y
  let n := Nat.factorial (c.cover.range.relIndex c.first.ker)
  let d := fun v => Nat.factorial ((c.L₀ v).relIndex (c.L v))
  let m := ∏ v, d v
  have hnm : n * m ≠ 0 := mul_ne_zero (Nat.factorial_pos _).ne'
    (Finset.prod_ne_zero_iff.mpr fun _ _ => (Nat.factorial_pos _).ne')
  have roots (v : V) : ∃ w : c.H₀ v, w ^ (n * m) = y v := by
    let := hroot v
    exact RootableBy.surjective_pow (c.H₀ v) ℕ hnm (y v)
  choose w hw using roots
  obtain ⟨x, hx⟩ := hsurj (1, fun v => QuotientGroup.mk (w v : c.H v))
  have hker : x ∈ c.first.ker := congrArg Prod.fst hx
  have hclass (v : V) : c.second x v = QuotientGroup.mk (w v : c.H v) :=
    congrFun (congrArg Prod.snd hx) v
  have hxpow : x ^ n ∈ c.cover.range :=
    (Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd hglobal hker
      (n := n) fun _ hp hle => Nat.dvd_factorial hp hle).1
  obtain ⟨z, hz⟩ := hxpow
  let t := fun v => (w v : c.H v) ^ n / (c.loc z v : c.H v)
  have ht (v : V) : t v ∈ c.L v := by
    apply QuotientGroup.eq_iff_div_mem.mp
    rw [QuotientGroup.mk_pow, ← c.commute, hz, map_pow, Pi.pow_apply, hclass]
  have ht₀ (v : V) : t v ^ m ∈ c.L₀ v :=
    (Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd (hlocal v) (ht v)
      (n := m) fun _ hp hle => (Nat.dvd_factorial hp hle).trans
        (Finset.dvd_prod_of_mem d (Finset.mem_univ v))).1
  refine ⟨(z ^ m, fun v => ⟨t v ^ m, ht₀ v⟩), ?_⟩
  funext v
  apply Subtype.ext
  change (c.loc (z ^ m) v : c.H v) * t v ^ m = (y v : c.H v)
  dsimp only [t]
  rw [map_pow, Pi.pow_apply, Subgroup.coe_pow, div_pow, mul_div_cancel,
    ← pow_mul, ← Subgroup.coe_pow, hw]

end Langlands.Stabilization.Descent
