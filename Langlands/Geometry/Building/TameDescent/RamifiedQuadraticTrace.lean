import Langlands.GroupScheme.Examples.SU3RootUnitaryLattices

/-! # Rescaling the trace-one bound in ramified quadratic root coordinates -/

noncomputable section

universe u v u' v'

namespace Langlands.GroupScheme.SU3Root

/-- Under an odd integral rescaling that respects the involutions, the two
normalized ramified quadratic valuations have proportionate trace-one maxima. -/
def TraceOneMuRescaleStatement : Prop :=
  ∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L]
    (K' : Type u') (L' : Type v') [Field K'] [Field L'] [Algebra K' L']
    [Algebra.IsQuadraticExtension K' L'] [Algebra.IsSeparable K' L']
    (ω : AddValuation L (WithTop ℝ)) (ω' : AddValuation L' (WithTop ℝ)),
    IsRamifiedQuadraticValuation K L ω → IsRamifiedQuadraticValuation K' L' ω' →
    ∀ (f : L →+* L') (e : ℕ), Odd e →
    (∀ x, f (conjugation K L x) = conjugation K' L' (f x)) →
    (∀ (x : L) (t : ℝ), ω x = (t : WithTop ℝ) →
      ω' (f x) = (((e : ℝ) * t : ℝ) : WithTop ℝ)) →
    mu K' L' ω' = (e : ℝ) * mu K L ω

theorem traceOneMuRescale : TraceOneMuRescaleStatement.{u, v, u', v'} := by
  intro K L _ _ _ _ _ K' L' _ _ _ _ _ ω ω' hω hω' f e he hconj hval
  let a := f hω.traceOneMax
  let a' := hω'.traceOneMax
  let t := (e : ℝ) * mu K L ω
  have ha : a + conjugation K' L' a = 1 := by
    change f hω.traceOneMax + conjugation K' L' (f hω.traceOneMax) = 1
    rw [← hconj, ← map_add, hω.traceOneMax_add, map_one]
  have hav : ω' a = (t : WithTop ℝ) := hval _ _ hω.omega_traceOneMax
  have hle := hω'.omega_le_mu ha
  rw [hav, WithTop.coe_le_coe] at hle
  refine le_antisymm ?_ hle
  by_contra! hlt
  have hlt' : ω' a < ω' a' := by
    rw [hav, hω'.omega_traceOneMax, WithTop.coe_lt_coe]
    exact hlt
  have hd : (a' - a) + conjugation K' L' (a' - a) = 0 := by
    rw [map_sub]
    linear_combination hω'.traceOneMax_add - ha
  have hdv : ω' (a' - a) = (t : WithTop ℝ) :=
    (ω'.map_sub_eq_of_lt_right hlt').trans hav
  have hne : a' - a ≠ 0 := by
    intro h
    rw [h, ω'.map_zero] at hdv
    exact WithTop.coe_ne_top hdv.symm
  obtain ⟨n, hn⟩ := hω'.traceZero_parity hne hd
  rw [hdv, WithTop.coe_eq_coe] at hn
  obtain ⟨z, hz, hzv⟩ := hω.exists_traceZero_omega_eq 0
  have hzv' : ω' (f z) = (((e : ℝ) * (1 / 2 + mu K L ω) : ℝ) : WithTop ℝ) :=
    hval _ _ (by simpa only [Int.cast_zero, zero_add] using hzv)
  have hz' : f z + conjugation K' L' (f z) = 0 := by
    rw [← hconj, ← map_add, hz, map_zero]
  have hzne : f z ≠ 0 := by
    intro h
    rw [h, ω'.map_zero] at hzv'
    exact WithTop.coe_ne_top hzv'.symm
  obtain ⟨m, hm⟩ := hω'.traceZero_parity hzne hz'
  rw [hzv', WithTop.coe_eq_coe] at hm
  have h : (2 : ℝ) * ((m : ℝ) - n) = (e : ℝ) := by
    dsimp only [t] at hn
    rw [mul_add] at hm
    linarith only [hm, hn]
  have h' : (2 : ℤ) * (m - n) = (e : ℤ) := by exact_mod_cast h
  obtain ⟨k, hk⟩ := he.exists_bit1
  omega

namespace IsRamifiedQuadraticValuation

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
  [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L]
  {ω : AddValuation L (WithTop ℝ)} (hω : IsRamifiedQuadraticValuation K L ω)

local notation "σ" => conjugation K L

/-- Changing the maximal trace-one element changes the unitary central coordinate
by an element of the trace-zero lattice at depth `s` whenever `s ≤ 2r`. -/
theorem correctionDifference_mem_traceZeroDepth {r s : ℝ} (hs : s ≤ 2 * r) {u v l : L}
    (hu : (r : WithTop ℝ) ≤ ω u) (hl : l + σ l = 1)
    (hlv : ω l = ((mu K L ω : ℝ) : WithTop ℝ)) :
    let z := (v - l * u * σ u) - (v - hω.traceOneMax * u * σ u)
    z + σ z = 0 ∧ ((s + mu K L ω : ℝ) : WithTop ℝ) ≤ ω z := by
  have heq : (v - l * u * σ u) - (v - hω.traceOneMax * u * σ u) =
      (hω.traceOneMax - l) * (u * σ u) := by ring
  have htr : (hω.traceOneMax - l) + σ (hω.traceOneMax - l) = 0 := by
    rw [map_sub]
    linear_combination hω.traceOneMax_add - hl
  have hnorm : σ (u * σ u) = u * σ u := by
    rw [map_mul, conjugation_involutive K L u, mul_comm]
  change _ ∧ ((s + mu K L ω : ℝ) : WithTop ℝ) ≤
    ω ((v - l * u * σ u) - (v - hω.traceOneMax * u * σ u))
  rw [heq]
  constructor
  · rw [map_mul, hnorm, ← add_mul, htr, zero_mul]
  · have hδ : ((mu K L ω : ℝ) : WithTop ℝ) ≤ ω (hω.traceOneMax - l) :=
      ω.map_le_sub (le_of_eq hω.omega_traceOneMax.symm) (le_of_eq hlv.symm)
    rw [ω.map_mul, ω.map_mul, hω.conjugation_eq]
    calc ((s + mu K L ω : ℝ) : WithTop ℝ)
        ≤ ((2 * r + mu K L ω : ℝ) : WithTop ℝ) :=
          WithTop.coe_le_coe.mpr (add_le_add hs le_rfl)
      _ = ((mu K L ω : ℝ) : WithTop ℝ) + ((r : WithTop ℝ) + (r : WithTop ℝ)) := by
          rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_eq_coe]
          ring
      _ ≤ _ := add_le_add hδ (add_le_add hu hu)

end IsRamifiedQuadraticValuation

end Langlands.GroupScheme.SU3Root
