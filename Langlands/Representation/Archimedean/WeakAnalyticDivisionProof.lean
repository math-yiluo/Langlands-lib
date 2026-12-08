import Langlands.Representation.Archimedean.WeakAnalyticDivision
import Langlands.Representation.Archimedean.WeakTaylorPoleCancellationProof

/-!
# Proof of simultaneous analytic division

The finite order of the scalar denominator sets the division power. Weak
Taylor pole cancellation provides the divided linear map at zero.
-/

noncomputable section

open Filter Langlands.Archimedean.RealBlockMultiplierAnalytic
open scoped Topology

namespace Langlands.Archimedean.WeakTaylorAffineIntertwiner

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem weakAnalyticDivision : WeakAnalyticDivisionStatement (V := V) (W := W) := by
  intro T U d e hT hU hfiniteT hfiniteU hd hdne he hinj heq
  have hdtop : analyticOrderAt d 0 ≠ ⊤ := by
    obtain ⟨z, hz⟩ := hdne
    intro h
    exact hz (congrFun ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 hd).mp h) z)
  let q := analyticOrderNatAt d 0
  have hq : (q : ℕ∞) = analyticOrderAt d 0 := Nat.cast_analyticOrderNatAt hdtop
  obtain ⟨g, hg, hg0, hdg⟩ := (hd 0).analyticOrderAt_eq_natCast.mp hq.symm
  simp only [sub_zero, smul_eq_mul] at hdg
  have horder : (q : ℕ∞) ≤ analyticOrderAt (fun z => d z * e z) 0 := by
    change (q : ℕ∞) ≤ analyticOrderAt (d * e) 0
    rw [analyticOrderAt_mul (hd 0) he, hq]
    exact le_self_add
  obtain ⟨A, hA, hlow, hT'0, _⟩ :=
    weakTaylorPoleCancellation T U (fun z => d z * e z) q (hT 0) hU
      hfiniteT hfiniteU ((hd 0).mul he) horder hinj heq
  have hA0 : A 0 = T 0 := by
    ext v : 1
    apply Module.eval_apply_injective ℂ
    ext ℓ
    simpa using hA 0 v ℓ
  let d' : ℂ → ℂ := fun z => if z = 0 then g 0 else d z / z ^ q
  let T' := divideParameterPower T (A q) q
  have hg' : d' =ᶠ[𝓝 (0 : ℂ)] g := by
    filter_upwards [hdg] with z hz
    by_cases hz0 : z = 0
    · simp [d', hz0]
    · simp only [d', ite_eq_right hz0, hz]
      exact mul_div_cancel_left₀ (g z) (pow_ne_zero q hz0)
  have hpow (z : ℂ) : AnalyticAt ℂ (fun t : ℂ => t ^ q) z := analyticAt_id.pow q
  refine ⟨q, d', T', ?_, by simpa [d'] using hg0, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z = 0
    · subst z
      exact hg.congr hg'.symm
    · apply ((hd z).div (hpow z) (pow_ne_zero q hz)).congr
      filter_upwards [eventually_ne_nhds hz] with t ht
      simp [d', ht]
  · intro z v
    by_cases hz : z = 0
    · subst z
      exact hT'0 v
    · intro ℓ
      apply (((hpow z).inv (pow_ne_zero q hz)).mul (hT z v ℓ)).congr
      filter_upwards [eventually_ne_nhds hz] with t ht
      simp [T', divideParameterPower, ht]
  · intro z
    by_cases hz : z = 0
    · subst z
      simpa [d'] using hdg.self_of_nhds
    · simp only [d', ite_eq_right hz]
      rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero q hz)]
  · intro z
    by_cases hz : z = 0
    · subst z
      by_cases hq0 : q = 0
      · simp [T', divideParameterPower, hq0, hA0]
      · simpa [zero_pow hq0] using hA0.symm.trans (hlow 0 (Nat.pos_of_ne_zero hq0))
    · simp [T', divideParameterPower, hz, smul_smul, pow_ne_zero q hz]

end Langlands.Archimedean.WeakTaylorAffineIntertwiner
