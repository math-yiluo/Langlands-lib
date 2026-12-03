import Langlands.Global.Arithmetic.HenniartCyclicCommonBaseRealizationStatement
import Langlands.Global.Arithmetic.HarrisProposition48SpacedData

/-! # A common CM base of even real degree -/

set_option autoImplicit false

universe uF

namespace Langlands.Global

open NumberField LocalFactor.CommonClosure

/-- Henniart's common-base realization with even degree of the maximal totally
real subfield of the base. `Harris.HasCommonBaseConfigurations` gives the
paired-place configurations over the specified place and completion. -/
def HenniartCommonBaseRealizationEvenStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p) (M : Extension F),
    letI := F.canonicalTopology
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsCMField E)
      (v₀ : FinitePlace E) (ι₀ : FiniteCompletion E v₀ ≃+* F.Carrier),
      Continuous ι₀ ∧ Continuous ι₀.symm ∧
      Harris.HasEvenRealDegree E ∧ Harris.HasCommonBaseConfigurations F M v₀ ι₀

end Langlands.Global
