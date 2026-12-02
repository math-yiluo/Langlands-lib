import Langlands.KTheory.TameSymbolDescentStatement

/-!
# Continuity of the tame symbol

For every valuation `v : Valuation F ℤᵐ⁰` on a field, the tame symbol is locally
constant for the valuation topology. This proves `TameSymbolContinuousStatement v`,
the continuity assertion of Milnor's *Introduction to Algebraic K-Theory*, Lemma 11.5.
-/

open Filter Topology
open scoped WithZero

namespace Langlands.KTheory

variable {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰)

/-- Multiplication by a principal unit preserves the tame symbol in the first variable. -/
private theorem tameSymbol_eq_of_principalRatio_left (a a' b : Fˣ)
    (h : v (((a / a' : Fˣ) : F) - 1) < 1) : tameSymbol v a b = tameSymbol v a' b := by
  calc
    tameSymbol v a b = tameSteinbergSymbol v ((a / a') * a') b := by
      rw [div_mul_cancel, tameSteinbergSymbol_apply]
    _ = tameSteinbergSymbol v (a / a') b * tameSteinbergSymbol v a' b :=
      (tameSteinbergSymbol v).map_mul_left _ _ _
    _ = tameSymbol v a' b := by
      rw [tameSteinbergSymbol_apply, tameSymbol_principalUnit_left v _ _ h, one_mul,
        tameSteinbergSymbol_apply]

/-- The tame symbol is locally constant for the valuation topology, hence continuous into the
discrete residue units. -/
theorem tameSymbol_continuous : TameSymbolContinuousStatement v := by
  let : Valued F ℤᵐ⁰ := Valued.mk' v
  let : TopologicalSpace (IsLocalRing.ResidueField v.valuationSubring)ˣ := ⊥
  change Continuous fun p : Fˣ × Fˣ ↦ tameSymbol v p.1 p.2
  rw [continuous_iff_continuousAt]
  intro p
  have hball : {x : F | v x < 1} ∈ 𝓝 (0 : F) := by
    rw [Valued.mem_nhds_zero (Γ₀ := ℤᵐ⁰)]
    refine ⟨1, fun x hx ↦ ?_⟩
    change v.restrict x < ((1 : v.ValueGroup₀ˣ) : v.ValueGroup₀) at hx
    change v x < 1
    simpa only [Units.val_one, Valuation.restrict_lt_iff_lt_embedding, map_one] using hx
  have hratio (g : Fˣ × Fˣ → Fˣ) (hg : Continuous g) :
      ∀ᶠ q in 𝓝 p, v (((g q / g p : Fˣ) : F) - 1) < 1 := by
    have hval : Continuous (fun q : Fˣ × Fˣ ↦ (g q : F)) := Units.continuous_val.comp hg
    have hcontinuous : Continuous (fun q ↦ ((g q : F) * (g p : F)⁻¹) - 1) := by
      simpa only [sub_eq_add_neg] using (hval.mul_const (g p : F)⁻¹).add_const (-1)
    have hzero : ((g p : F) * (g p : F)⁻¹) - 1 = 0 := by
      rw [mul_inv_cancel₀ (g p).ne_zero, sub_self]
    have htendsto := (hcontinuous.continuousAt (x := p)).tendsto
    rw [hzero] at htendsto
    have hclose : ∀ᶠ q in 𝓝 p, v (((g q : F) * (g p : F)⁻¹) - 1) < 1 :=
      htendsto hball
    filter_upwards [hclose] with q hq
    rw [Units.val_div_eq_div_val, div_eq_mul_inv]
    exact hq
  apply tendsto_const_nhds.congr'
  filter_upwards [hratio Prod.fst continuous_fst, hratio Prod.snd continuous_snd] with q ha hb
  symm
  calc
    tameSymbol v q.1 q.2 = tameSymbol v p.1 q.2 :=
      tameSymbol_eq_of_principalRatio_left v q.1 p.1 q.2 ha
    _ = tameSymbol v p.1 p.2 := by
      rw [tameSymbol_swap v q.2 p.1, tameSymbol_swap v p.2 p.1,
        tameSymbol_eq_of_principalRatio_left v q.2 p.2 p.1 hb]

end Langlands.KTheory
