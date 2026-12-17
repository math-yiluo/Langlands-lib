import Langlands.Ngo.Nonstandard.HaarIndexProof

/-! # Cancellation of compact open volumes in local counts -/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace Langlands.Ngo.Nonstandard

universe u v

/-- Cancel the common nonzero mass after balancing the counts by the indices. -/
theorem haarCount {G : Type u} {H : Type v} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [T2Space G] [T2Space H] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
    (f : G →* H) (U : OpenSubgroup G) (V : OpenSubgroup H) (μ : Measure G) (ν : Measure H) :
    HaarCountStatement f U V μ ν := by
  intro hU hV h I a b M N x y hM hN
  obtain ⟨W, hW, _⟩ := h.2.2
  obtain ⟨ha, _, he⟩ := haarIndex f U V μ ν ⟨W, hW⟩ hU hV h.1 h.2.1
  have hvol : (a : ℂ) * (μ (U : Set G)).toReal = (b : ℂ) * (ν (V : Set H)).toReal := by
    have hreal := congrArg ENNReal.toReal (he.mp h)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, Complex.ofReal_mul,
      Complex.ofReal_natCast] using congrArg Complex.ofReal hreal
  have : μ.IsHaarMeasure := h.1
  have hpos := ENNReal.toReal_pos (U.isOpen.measure_pos μ ⟨1, U.one_mem⟩).ne'
    (hU.measure_lt_top (μ := μ)).ne
  have hne : (a : ℂ) * (μ (U : Set G)).toReal ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr ha.ne') (Complex.ofReal_ne_zero.mpr hpos.ne')
  rw [hM, hN, ← mul_assoc, ← mul_assoc, ← hvol, mul_right_inj' hne]

end Langlands.Ngo.Nonstandard
