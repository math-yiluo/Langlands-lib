import Langlands.Endoscopy.Tempered.LeviDescentStatement

/-! # Proof of descent of a twisted endoscopic character identity to a twisted Levi -/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange

universe u v uI uH uW w

/-- The twisted trace of a related test is computed on its twisted constant term, which
is a sum of product tests; the trace of each product test is the product of the factor
traces, and these are the values supplied by the factor relations. -/
theorem leviDescent : LeviDescentStatement.{u, v, uI, uH, uW, w} := by
  intro G _ _ _ _ _ _ _ _ _ μ _ V _ _ π hπ A ι _ _ H _ _ _ _ _ _ _ _ _ ν _ W _ _ ρ hρ B Match
    ct Y Tr S hind hlevi hexact
  have single : ∀ f h, Tr f h → twistedDistribution μ π hπ A f = S h := by
    intro f h hfh
    obtain ⟨n, a, z, hct, hm, hS⟩ := hlevi f h hfh
    rw [hind f, hct, map_sum, hS]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [twistedDistribution_external_piTensor ν ρ hρ B (a l)]
    exact Finset.prod_congr rfl fun i _ => hexact i _ _ (hm l i)
  refine ⟨single, ?_, ?_⟩
  · rintro f z ⟨n, c, φ, h, hm, rfl, rfl⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, single _ _ (hm k), smul_eq_mul]
  · intro htot f
    obtain ⟨h, hfh⟩ := htot f
    exact ⟨S h, 1, fun _ => 1, fun _ => f, fun _ => h, fun _ => hfh, by simp, by simp⟩

end Langlands.Endoscopy.Tempered
