import Langlands.RingTheory.TwistedTraceNullHomotopicStatement
import Langlands.RingTheory.TwistedHattoriStallingsTrace.ChangeOfFamily

/-!
# Proof: vanishing of a null-homotopic alternating sum of twisted traces

`Langlands.twistedTraceNullHomotopic` proves `Langlands.TwistedTraceNullHomotopicStatement`.
-/

namespace Langlands

universe u v

/-- `z · Σ_{i ≤ N} (-1)^i tr_θ(t_i) = 0` when `∂ s + s ∂ = z • id` with `s` commuting with the
`t_i`. With `A_i = tr_θ(∂_i ∘ s_i ∘ t_i)` for `i < N` and `A_N = 0`, one has
`z · tr_θ(t_0) = A_0` and `z · tr_θ(t_{i+1}) = A_{i+1} + A_i`, and the alternating sum
telescopes. -/
theorem twistedTraceNullHomotopic : TwistedTraceNullHomotopicStatement.{u, v} := by
  intro B _ θ N P _ _ _ _ t d s z hz hst h0 hstep
  let A : ℕ → TwistedCocentre B θ := fun i =>
    if i < N then twistedTrace ((d i).comp ((s i).comp (t i))) else 0
  -- `z · tr_θ(t_0) = A_0`
  have hc0 : TwistedCocentre.centralMul θ z hz (twistedTrace (t 0)) = A 0 := by
    by_cases hN : 0 < N
    · rw [← twistedTrace_eq_centralMul z hz (t 0) ((d 0).comp ((s 0).comp (t 0)))
        (fun y => by simpa [hN] using h0 (t 0 y))]
      simp [A, hN]
    · rw [← twistedTrace_eq_centralMul z hz (t 0) 0
        (fun y => by simpa [hN] using h0 (t 0 y)), twistedTrace_zero]
      simp [A, hN]
  -- `tr_θ(s_i ∘ ∂_i ∘ t_{i+1}) = A_i` by the trace property
  have hcomm : ∀ i, i < N →
      twistedTrace ((s i).comp ((d i).comp (t (i + 1)))) = A i := by
    intro i hi
    rw [← twistedTrace_comp_comm (s i) ((d i).comp (t (i + 1)))]
    have : ((d i).comp (t (i + 1))).comp (s i) = (d i).comp ((s i).comp (t i)) := by
      ext y
      simp [hst i hi y]
    simp [A, hi, this]
  -- `z · tr_θ(t_{i+1}) = A_{i+1} + A_i`
  have hc : ∀ i, i + 1 ≤ N →
      TwistedCocentre.centralMul θ z hz (twistedTrace (t (i + 1))) = A (i + 1) + A i := by
    intro i hi
    rw [← hcomm i (by omega)]
    by_cases hN : i + 1 < N
    · rw [← twistedTrace_eq_centralMul z hz (t (i + 1))
        ((d (i + 1)).comp ((s (i + 1)).comp (t (i + 1))) +
          (s i).comp ((d i).comp (t (i + 1))))
        (fun y => by simpa [hN] using hstep i hi (t (i + 1) y)), twistedTrace_add]
      simp [A, hN]
    · rw [← twistedTrace_eq_centralMul z hz (t (i + 1)) ((s i).comp ((d i).comp (t (i + 1))))
        (fun y => by simpa [hN] using hstep i hi (t (i + 1) y))]
      simp [A, hN]
  -- the partial alternating sums
  have key : ∀ n, n ≤ N →
      TwistedCocentre.centralMul θ z hz
        (∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i • twistedTrace (t i)) = (-1 : ℤ) ^ n • A n := by
    intro n
    induction n with
    | zero => intro _; simp [hc0]
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, map_add, map_zsmul, ih (by omega), hc n hn, pow_succ,
        mul_neg_one, neg_smul, neg_smul, smul_add]
      abel
  rw [key N le_rfl]
  simp [A]

end Langlands
