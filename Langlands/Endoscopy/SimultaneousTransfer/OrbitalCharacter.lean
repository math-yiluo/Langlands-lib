import Langlands.Endoscopy.SimultaneousTransfer.Centralizer
import Langlands.Analysis.Local.QuotientConjugateProof

/-! # Changing the representative in a character-weighted twisted orbital integral -/

namespace Langlands.Endoscopy.SimultaneousTransfer

open MeasureTheory QuotientIntegration
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v

/-- The orbital integral transforms by the inverse character, cancelling the
character of the factor. A nonzero factor forces triviality on the full centralizer. -/
theorem orbitalCharacter : OrbitalCharacterStatement.{u,v} := by
  intro G _ _ _ _ _ _ _ X B p g H J h j dg _ m n e he hm ω f
  have hw (a : H) : ω (e a).val = ω a.val := by
    rw [he, map_mul, map_mul, map_inv, mul_comm (ω g)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  have hker : J ≤ ω.ker ↔ H ≤ ω.ker := by
    constructor
    · intro hj a ha
      exact (hw ⟨a, ha⟩).symm.trans (hj (e ⟨a, ha⟩).property)
    · intro hh b hb
      obtain ⟨a, ha⟩ := e.surjective ⟨b, hb⟩
      change ω (⟨b, hb⟩ : J).val = 1
      rw [← ha, hw]
      exact hh a.property
  obtain ⟨q, hq, _, hp⟩ := conjugateMeasure G H J n.closed g⁻¹ e
    (by simpa only [inv_inv] using he) dg m.dh n.dh hm m.ν m.compat
  have hweight (z : LeftQuotient H) :
      weightedOrbit B (B.conj g p) j ω f (q z) =
        (↑((ω g)⁻¹) : ℂ) * weightedOrbit B p h ω f z := by
    by_cases hh : H ≤ ω.ker
    · induction z using Quotient.inductionOn with
      | h x =>
        rw [hq]
        simp only [weightedOrbit, dite_eq_left hh, dite_eq_left (hker.mpr hh),
          descend_mk, ← B.conj_mul, mul_inv_cancel_left, map_mul, map_inv,
          Units.val_mul, mul_assoc]
    · simp [weightedOrbit, hh, mt hker.mp hh]
  have horb : orbital B (B.conj g p) j n ω f =
      (↑((ω g)⁻¹) : ℂ) * orbital B p h m ω f := by
    refine (MeasurePreserving.integral_comp' (f := q.toMeasurableEquiv)
      (hp n.ν n.compat) (weightedOrbit B (B.conj g p) j ω f)).symm.trans ?_
    change (∫ z, weightedOrbit B (B.conj g p) j ω f (q z) ∂m.ν) = _
    simp_rw [hweight]
    exact integral_const_mul _ _
  refine ⟨horb, fun Δ hΔ => ⟨?_, ?_⟩⟩
  · intro hne z hz
    have hz' : B.conj z p = p := hz
    have heq := hΔ z p
    rw [hz'] at heq
    change ω z = 1
    apply Units.ext
    apply mul_right_cancel₀ hne
    rw [Units.val_one, one_mul, ← heq]
  · rw [hΔ, horb, mul_mul_mul_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

end Langlands.Endoscopy.SimultaneousTransfer
