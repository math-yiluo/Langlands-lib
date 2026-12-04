import Langlands.Shimura.Unitary.HarrisUnitarySmoothDifferential

/-! # Density of the compact-finite smooth constituent

For a discrete subgroup `Δ` of the norm-one group `G¹` with compact quotient `Δ \ G¹`, a
square-integrable realization `L` and a closed subspace `H` of `L²` invariant under right
translation, the classes of the compact-finite smooth functions whose class lies in `H`
(`harrisUnitaryConstituent L H`) are dense in `H`. This is Wallach, *Real reductive groups I*,
§3.3.5 (`H_K` is dense in `H`), read through the identification of smooth vectors with smooth
functions. This file states it and does not prove it. See
`HarrisUnitaryConstituentDensityStatement.md`. -/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.QuotientIntegration

variable (n : ℕ) (I : Type) [Fintype I] [DecidableEq I] (d : I)

/-- The additive group structure of the smooth functions, named so that it does not clash with
the unnamed local instances of other modules. -/
local instance harrisUnitaryConstituentDensityAddCommGroup
    (Δ : Subgroup (HarrisUnitaryGroup n I d)) :
    AddCommGroup (harrisUnitarySmoothQuotient n I d Δ) :=
  Submodule.addCommGroup _

/-- Density of the compact-finite smooth constituent (Wallach, *Real reductive groups I*,
§3.3.5): for a closed subspace `H` of a square-integrable realization that is invariant under
right translation, every element of `H` is a limit of classes of compact-finite smooth
functions whose class lies in `H`. -/
def HarrisUnitaryConstituentDenseStatement : Prop :=
  1 < n →
  ∀ (Δ : Subgroup (HarrisUnitaryGroup n I d)) (_ : DiscreteTopology Δ)
    (_ : CompactSpace (LeftQuotient Δ))
    (L : HarrisUnitaryQuotientL2 n I d Δ) (H : Submodule ℂ (Lp ℂ 2 L.measure)),
    IsClosed (H : Set (Lp ℂ 2 L.measure)) →
    (∀ g f, f ∈ H → L.rightAction g f ∈ H) →
    H ≤ ((harrisUnitaryConstituent L H).map L.smoothEmbedding).topologicalClosure

end Langlands.Shimura
