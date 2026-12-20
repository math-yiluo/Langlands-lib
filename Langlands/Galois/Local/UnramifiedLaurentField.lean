import Langlands.Galois.FiniteField.Frobenius
import Langlands.Galois.Local.SeparableUnramifiedCompletedValuation
import Langlands.Correspondence.Laumon.LaurentConstantExtension

/-! # Completed maximal unramified extension of a Laurent series field -/

noncomputable section

namespace Langlands.LocalGalois.Separable.UnramifiedCompletion

open ValuativeRel

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel
attribute [local instance] Langlands.Henniart.Laumon.laurentSeriesAlgebra

universe u

/-- The Laurent expansion identifies the valuation rings and describes both
Frobenius conventions coefficient by coefficient. -/
def UnramifiedLaurentFieldStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Finite k] [Field K] [Algebra k K] [IsAlgClosure k K],
    let F := LaurentSeries k
    let L := CompletedField F
    let E := LaurentSeries K
    let φ := completedFieldArithmeticFrobenius F
    ∃ e : L ≃ₐ[F] E,
      (∀ z, e z ∈ Set.range (algebraMap ↥𝒪[E] E) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L)) ∧
      (∀ z n, (e (φ z)).coeff n = Galois.FiniteField.arithmetic k K ((e z).coeff n)) ∧
      ∀ z n, (e (φ⁻¹ z)).coeff n = Galois.FiniteField.geometric k K ((e z).coeff n)

end Langlands.LocalGalois.Separable.UnramifiedCompletion
