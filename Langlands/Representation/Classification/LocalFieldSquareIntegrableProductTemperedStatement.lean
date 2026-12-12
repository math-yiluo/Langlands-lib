import Langlands.AllFieldBZ.Representation.Induction.BlockFactors
import Langlands.JacquetLanglands.EssentiallySquareIntegrable
import Langlands.Representation.Classification.Tempered

/-!
# Statement: a product of square-integrable representations of `GL_n` is tempered

For a nonarchimedean local field `F` given by instances (`IsNonarchimedeanLocalField`), with
representations on complex vector spaces and normalized parabolic induction
`normalizedProductInduced` from standard upper block parabolic subgroups,
`LocalFieldSquareIntegrableProductTemperedStatement` states that a product `σ₁ × ⋯ × σ_k` of
irreducible square-integrable representations is irreducible and tempered (Jacquet; Kudla,
Proposition 2.2.1 and the discussion following it). See the paired Markdown.
-/

noncomputable section

namespace Langlands.Classification

open MeasureTheory
open Langlands.GeneralLinear (BlockShape)

/-- Jacquet's theorem on tempered representations (Kudla, *The local Langlands correspondence:
the non-archimedean case*, Proposition 2.2.1 and the discussion following it): over a
nonarchimedean local field `F`, for a block shape `B = (r₁, …, r_k)` of `r` and irreducible
square-integrable representations `σᵢ` of `GL_{rᵢ}(F)`, the normalized product
`σ₁ × ⋯ × σ_k` is irreducible and tempered modulo the centre for every Haar measure on
`GL_r(F) / Z`. -/
def LocalFieldSquareIntegrableProductTemperedStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r : ℕ) (B : BlockShape r)
    (V : Fin B.length → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (σ : ∀ i, Representation ℂ (GeneralLinear (B.size i) F) (V i)),
    let T : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData :=
      LocalFieldData.ofInstances F
    let QL := GeneralLinear r F ⧸ Subgroup.center (GeneralLinear r F)
    letI : MeasurableSpace QL := borel QL
    (∀ i, (σ i).IsIrreducible ∧ JacquetLanglands.IsSquareIntegrable (σ i)) →
      (T.normalizedProductInduced B σ).IsIrreducible ∧
        ∀ (μ : Measure QL) [μ.IsHaarMeasure],
          IsTemperedModCenter (G := GeneralLinear r F) (T.normalizedProductInduced B σ) μ

end Langlands.Classification
