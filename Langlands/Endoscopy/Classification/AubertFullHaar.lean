import Langlands.Endoscopy.Classification.AubertCompactCore
import Langlands.HarmonicAnalysis.HaarLine.Quotient

/-! # Common rescaling of the two centralizer measures -/

noncomputable section
open MeasureTheory
open scoped NNReal ENNReal
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open SimultaneousTransfer QuotientIntegration
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe u

namespace Counting
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    {dg : Measure G} {H Z : Subgroup G} {le : H ≤ Z}

/-- Change the centralizer Haar measure while keeping the ambient Haar measure fixed. -/
def rescaleOrbit (m : OrbitMeasure dg H) (c : ℝ≥0) (hc : c ≠ 0) : OrbitMeasure dg H := by
  let : NeZero c := ⟨hc⟩
  have : (c • m.dh).IsHaarMeasure := Measure.IsHaarMeasure.nnreal_smul m.dh hc
  refine ⟨m.closed, c • m.dh, (1 / c) • m.ν, ?_⟩
  simpa only [one_smul] using m.compat.smul_smul (a := 1) one_ne_zero hc

/-- A common scale cancels in the Weil formula for the component quotient. -/
def Pair.rescale (m : Pair dg le) (c : ℝ≥0) (hc : c ≠ 0) : Pair dg le := by
  let : NeZero c := ⟨hc⟩
  have : (c • m.components.dhz).IsHaarMeasure :=
    Measure.IsHaarMeasure.nnreal_smul m.components.dhz hc
  refine ⟨rescaleOrbit m.neutral c hc, rescaleOrbit m.full c hc,
    { finite := m.components.finite
      dhz := c • m.components.dhz
      transport := m.components.transport.smul_measure c
      count := ?_ }⟩
  change IsCompatible (H.subgroupOf Z) (c • m.full.dh) (c • m.components.dhz) Measure.count
  simpa only [div_self hc, one_smul] using m.components.count.smul_smul hc hc

private theorem mass_ne_zero (m : OrbitMeasure dg Z) (h : HasCompactPart Z) :
    (m.dh (compactPart Z)).toNNReal ≠ 0 := by
  intro hn
  have he := ENNReal.coe_toNNReal (h.1.measure_ne_top (μ := m.dh))
  rw [hn, ENNReal.coe_zero] at he
  exact (Measure.measure_pos_of_nonempty_interior m.dh h.2).ne' he.symm

def unitOrbit (m : OrbitMeasure dg Z) (h : HasCompactPart Z) : OrbitMeasure dg Z :=
  rescaleOrbit m _ (inv_ne_zero (mass_ne_zero m h))

theorem unitOrbit_volume (m : OrbitMeasure dg Z) (h : HasCompactPart Z) :
    (unitOrbit m h).dh (compactPart Z) = 1 := by
  have h0 := (Measure.measure_pos_of_nonempty_interior m.dh h.2).ne'
  have ht := h.1.measure_ne_top (μ := m.dh)
  change ((m.dh (compactPart Z)).toNNReal⁻¹ • m.dh) (compactPart Z) = 1
  rw [Measure.smul_apply, Measure.nnreal_smul_coe_apply, ENNReal.coe_inv (mass_ne_zero m h),
    ENNReal.coe_toNNReal ht, ENNReal.inv_mul_cancel h0 ht]

/-- Give the compact part of the full centralizer mass one. -/
def Pair.normalized (m : Pair dg le) (h : HasCompactPart Z) : Pair dg le :=
  m.rescale _ (inv_ne_zero (mass_ne_zero m.full h))

theorem Pair.volume (m : Pair dg le) (h : HasCompactPart Z) :
    (m.normalized h).full.dh (compactPart Z) = 1 :=
  unitOrbit_volume m.full h

end Counting
end Langlands.Endoscopy.Classification.PrincipalCuts
