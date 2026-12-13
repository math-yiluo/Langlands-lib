import Langlands.BaseChange.WeylIntegrationData

namespace Langlands.KazhdanPatterson

open MeasureTheory BaseChange

/-- The Haar change of variables for summing over power fibres of rational maximal tori.
On the regular locus the fibre may be taken in the ambient general linear group. -/
def KPWeylTorusPowerIntegralStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (r n : ℕ) [NeZero n] (T : WeylTorus F r)
    [MeasurableSpace (GeneralLinear r F)] [BorelSpace (GeneralLinear r F)]
    (μ : Measure T.val) [μ.IsHaarMeasure] (f g : T.val → ℂ),
    Integrable f μ → Integrable g μ →
    (∀ y, y ∉ T.regularPoints → g y = 0) →
    (∀ y, y ∈ T.regularPoints → g y =
      ∑ᶠ (x : GeneralLinear r F) (_ : x ^ n = y.val),
        open Classical in if h : x ∈ T.val then f ⟨x, h⟩ else 0) →
    (∫ y, g y ∂μ) = (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r *
      ∫ x, f x ∂μ

end Langlands.KazhdanPatterson
