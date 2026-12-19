import Langlands.Endoscopy.Outer.WhittakerTraceStatement

/-! # Trace and scalar action on the Whittaker line -/

namespace Langlands.Endoscopy.Outer
open Whittaker

/-- The pullback trace characterizes the action with the zero-space convention
and is a sign whenever there is a nonzero equivariant functional. -/
theorem whittakerTraceCriterion : WhittakerTraceStatement := by
  intro G _ V _ _ ε U χ h π hε hdim
  have acts (t : ℂ) : ActsBy ε U χ π t ↔
      (Subsingleton (functionals U χ π) → t = 0) ∧ pullback h π = t • LinearMap.id := by
    refine and_congr_right fun _ => ⟨fun ht => ?_, fun ht ℓ => ?_⟩
    · exact LinearMap.ext fun ℓ => Subtype.ext (ht ℓ)
    · exact congrArg Subtype.val (LinearMap.congr_fun ht ℓ)
  rcases hdim with hzero | hone
  · have htr : whittakerTrace h π = 0 := by
      have hz : pullback h π = 0 := LinearMap.ext fun _ => Subsingleton.elim _ _
      rw [whittakerTrace, hz, map_zero]
    rw [htr]
    refine ⟨fun t => ?_, fun hn => (not_subsingleton_iff_nontrivial.mpr hn hzero).elim⟩
    rw [acts]
    exact ⟨fun ht => ht.1 hzero, fun ht =>
      ⟨fun _ => ht, LinearMap.ext fun _ => Subsingleton.elim _ _⟩⟩
  · have := Module.finite_of_finrank_eq_succ hone
    have hn := Module.nontrivial_of_finrank_eq_succ hone
    obtain ⟨c, hc, hu⟩ :=
      LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hone (pullback h π)
    have htr : whittakerTrace h π = c := by
      rw [whittakerTrace, hc, map_smul, LinearMap.trace_id, hone, Nat.cast_one, smul_eq_mul, mul_one]
    rw [htr]
    constructor
    · intro t
      rw [acts]
      refine ⟨fun ht => hu t ht.2, ?_⟩
      rintro rfl
      exact ⟨fun hz => (not_subsingleton_iff_nontrivial.mpr hn hz).elim, hc⟩
    · intro _
      obtain ⟨ℓ, hℓ⟩ := exists_ne (0 : functionals U χ π)
      have hsq : pullback h π (pullback h π ℓ) = ℓ := by
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        change ℓ.val (π ε (π ε x)) = ℓ.val x
        rw [← Module.End.mul_apply, ← map_mul, ← pow_two, hε, map_one, Module.End.one_apply]
      apply sq_eq_one_iff.mp
      apply smul_left_injective ℂ hℓ
      simpa only [hc, LinearMap.smul_apply, LinearMap.id_apply, pow_two, mul_smul, one_smul] using hsq

end Langlands.Endoscopy.Outer
