import Langlands.Endoscopy.GenericIntertwining.WeylDecompositionStatement

noncomputable section

open MeasureTheory

namespace Langlands.Endoscopy.GenericIntertwining

open HarmonicAnalysis.SmoothWeakIntegral

universe u v

/-- If conjugation transports the same-Levi quotient measure to the Weyl quotient
measure, the two unnormalized operators agree after left translation. -/
theorem weylDecomposition : WeylDecompositionStatement.{u, v} := by
  intro G _ _ _ _ V _ _ D E x Q h π hM hπ _ _ μ ν hμ J J' hJ hJ'
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext g
  obtain ⟨H, hH, ht⟩ := hJ f g
  have ht' : HasIntegral π ν (fun q => H (h.quotient q)) (E.eval (x.act π) (J f) g) := by
    intro ℓ
    refine ⟨hμ.integrable_comp_of_integrable (ht ℓ).1, ?_⟩
    have hm := (ht ℓ).1.aestronglyMeasurable
    rw [← hμ.map_eq] at hm
    rw [← integral_map hμ.measurable.aemeasurable hm, hμ.map_eq]
    exact (ht ℓ).2
  change E.eval (x.act π) (J f) g = (1 : ℂ) • Q.toParabolic.eval π (J' f) (x.rep⁻¹ * g)
  rw [one_smul]
  refine ht'.unique (Plancherel.StandardIntertwining.compactCofinal hM) hπ ?_
  refine (hasWeylIntegral_iff_of_formula _ ?_).mp (hJ' f (x.rep⁻¹ * g))
  intro v
  rw [Lift.Transports.quotient_mk, hH]
  congr 1
  group

end Langlands.Endoscopy.GenericIntertwining
