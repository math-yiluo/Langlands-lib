import Langlands.AllFieldBZ.Representation.Induction.BlockFactors
import Langlands.JacquetLanglands.EssentiallySquareIntegrable
import Langlands.Representation.Classification.Tempered

/-!
# Statement: the factors of an essentially tempered product share their exponent

For a nonarchimedean local field `F` given by instances (`IsNonarchimedeanLocalField`), with
representations on complex vector spaces and normalized parabolic induction
`normalizedProductInduced` from standard upper block parabolic subgroups,
`LocalFieldEssentiallyTemperedProductExponentStatement` states: if a product `ρ₁ × ⋯ × ρ_k` of
irreducible essentially square-integrable representations is isomorphic to an irreducible
essentially tempered representation, then one real `e` makes every `ρᵢ ν^{-e}`
square-integrable, where `ν = |det|` (Kudla, Proposition 2.2.1 and Theorem 2.2.2). See the paired
Markdown.
-/

noncomputable section

namespace Langlands.Classification

open MeasureTheory
open Langlands.GeneralLinear (BlockShape)

/-- The exponents of an irreducible essentially tempered product (Kudla, *The local Langlands
correspondence: the non-archimedean case*, Proposition 2.2.1 and Theorem 2.2.2): over a
nonarchimedean local field `F`, let `B = (r₁, …, r_k)` be a block shape of `r`, let `ρᵢ` be
irreducible essentially square-integrable representations of `GL_{rᵢ}(F)`, and let `π` be an
irreducible representation of `GL_r(F)`, essentially tempered modulo the centre for every Haar
measure on `GL_r(F) / Z`, and isomorphic to the normalized product `ρ₁ × ⋯ × ρ_k`. Then there is
a real `e` such that every `ρᵢ ν^{-e}` is square-integrable modulo the centre. -/
def LocalFieldEssentiallyTemperedProductExponentStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r : ℕ) (B : BlockShape r)
    (V : Fin B.length → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ (GeneralLinear (B.size i) F) (V i))
    (W : Type) [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GeneralLinear r F) W),
    let T : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData :=
      LocalFieldData.ofInstances F
    let QL := GeneralLinear r F ⧸ Subgroup.center (GeneralLinear r F)
    letI : MeasurableSpace QL := borel QL
    (∀ i, (ρ i).IsIrreducible ∧ JacquetLanglands.IsEssentiallySquareIntegrable (ρ i)) →
    π.IsIrreducible →
    (∀ (μ : Measure QL) [μ.IsHaarMeasure],
      IsEssentiallyTemperedModCenter (JacquetLanglands.determinantNorm F r) π μ) →
    Nonempty (π.Equiv (T.normalizedProductInduced B ρ)) →
    ∃ e : ℝ, ∀ i, JacquetLanglands.IsSquareIntegrable
      (realPowerTwist (JacquetLanglands.determinantNorm F (B.size i)) (-e) (ρ i))

end Langlands.Classification
