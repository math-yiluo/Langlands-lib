import Langlands.Endoscopy.SimultaneousTransfer.OrbitalCharacter

/-! # The component index in a twisted orbital integral -/

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer

open MeasureTheory QuotientIntegration
open scoped ENNReal
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v

/-- Counting the components scales the quotient measure by the index. A character
nontrivial on the full centralizer forces the smaller-subgroup integral to vanish. -/
theorem centralizerIndex : CentralizerIndexStatement.{u,v} := by
  intro G _ _ _ _ _ _ _ _ X _ B hB p H h hcomm dg _ m n hc k
  obtain ⟨c⟩ := hc
  have : Finite (LeftQuotient (H.subgroupOf (B.centralizer p))) := c.finite
  have hcount : Measure.count (Set.univ : Set (LeftQuotient (H.subgroupOf (B.centralizer p)))) =
      (k : ℝ≥0∞) := by
    rw [Measure.count_univ, ENat.card_eq_coe_natCard, ENat.toENNReal_coe]
    rfl
  have hmap : m.ν.map (leftQuotientProjection h) = (k : ℝ≥0∞) • n.ν := by
    rw [← hcount]
    exact IsCompatible.map_leftQuotientProjection h n.closed m.closed c.transport
      n.compat m.compat c.count (by rw [hcount]; exact ENNReal.natCast_ne_top _)
  refine ⟨hmap, ?_⟩
  intro ω hω f hf
  by_cases hZ : B.centralizer p ≤ ω.ker
  · refine ⟨fun hn => (hn hZ).elim, ?_⟩
    have hconj : Continuous (fun x => B.conj x p) :=
      hB.continuous_right.comp
        ((hB.continuous_left.comp (continuous_inv.prodMk continuous_const)).prodMk continuous_id)
    have hcont : Continuous (weightedOrbit B p le_rfl ω f) := by
      apply (leftQuotient_isOpenQuotientMap (B.centralizer p)).isQuotientMap.continuous_iff.mpr
      rw [weightedOrbit, dite_eq_left hZ]
      exact hω.mul (hf.comp hconj)
    have hpull : weightedOrbit B p h ω f =
        fun q => weightedOrbit B p le_rfl ω f (leftQuotientProjection h q) := by
      rw [weightedOrbit, dite_eq_left (h.trans hZ), weightedOrbit, dite_eq_left hZ]
      funext q
      induction q using Quotient.inductionOn with
      | h x => rfl
    have : Nonempty (LeftQuotient (H.subgroupOf (B.centralizer p))) := ⟨leftQuotientMap _ 1⟩
    have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    unfold orbital
    rw [hpull, ← integral_map (continuous_leftQuotientProjection h).measurable.aemeasurable
        hcont.aestronglyMeasurable, hmap, integral_smul_measure, ENNReal.toReal_natCast,
      Complex.real_smul, Complex.ofReal_natCast, inv_mul_cancel_left₀ hk]
  · have hzero : orbital B p h m ω f = 0 := by
      by_contra hne
      apply hZ
      intro z hz
      have hfix : B.conj z p = p := hz
      have j : H ≤ B.centralizer (B.conj z p) := by rw [hfix]; exact h
      have he := (orbitalCharacter B p z H H h j dg m m (ContinuousMulEquiv.refl H)
        (fun a => (hcomm z hz a a.property).inv_mul_cancel.symm) (MeasurePreserving.id m.dh) ω f).1
      have hrep (q : X) (i : H ≤ B.centralizer q) (hq : q = p) :
          orbital B q i m ω f = orbital B p h m ω f := by subst q; rfl
      rw [hrep _ j hfix] at he
      exact inv_eq_one.mp (Units.ext (mul_right_cancel₀ hne (he.symm.trans (one_mul _).symm)))
    refine ⟨fun _ => hzero, ?_⟩
    rw [hzero, mul_zero, orbital, weightedOrbit, dite_eq_right hZ]
    simp

end Langlands.Endoscopy.SimultaneousTransfer
