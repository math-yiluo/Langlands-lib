import Langlands.Shimura.PEL.HarrisNormOneCoefficientDensityReductionStatement
import Langlands.Analysis.PiSpanClosureFinsupp

/-! # Orbital density of a discrete-series coefficient from its vanishing form -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open Langlands.TraceFormula

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- The vanishing form of orbital density implies its closure-of-span form. -/
theorem harrisNormOneCoefficientDensity_of_orbitalVanishing :
    HarrisNormOneCoefficientDensityReductionStatement.{u,v,w,h} D C := by
  intro hvan χ μ hμ P₀ x d hds hcent hnorm γ hγ c O
  refine Langlands.Analysis.mem_closure_span_of_forall_finsupp fun a ha => ?_
  rw [Finsupp.sum_option_index _ _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  refine hvan χ μ hμ P₀ x d hds hcent hnorm (a none) a.some ?_ γ hγ c O
  intro P Θ htemp hcen hΘ
  have h0 := ha _ ⟨P, Θ, htemp, hcen, hΘ, rfl⟩
  rwa [Finsupp.sum_option_index _ _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)] at h0

end Langlands.Shimura.KottwitzReal
