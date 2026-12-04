import Langlands.Shimura.Unitary.HarrisUnitarySmoothDifferential

/-! # Completeness of the smooth functions on a compact quotient of the norm-one group

Let `Δ` be a discrete subgroup of the norm-one group `G¹` with compact quotient `Δ \ G¹`, let
`π` be a Lie algebra action on the smooth functions `S∞` that differentiates right translation
along tangent curves, and let `L` be a square-integrable realization with injective embedding
`ι : S∞ → L²(Δ \ G¹)`. The statement `HarrisUnitarySmoothCompletenessStatement` says that `S∞`
is complete for the square means of all derivatives: if a sequence `f k` of smooth functions is
such that `ι(X₁ ⋯ X_m f k)` is a Cauchy sequence in `L²` for every word `X₁ ⋯ X_m` in `𝔤¹`, then
there is a smooth function `g` with `ι(X₁ ⋯ X_m f k) → ι(X₁ ⋯ X_m g)` for every word.

The proposition is the sequential completeness consequence of identifying the smooth functions
on `Δ \ G¹` with the Fréchet space of smooth vectors of the right regular representation on
`L²(Δ \ G¹)` (Borel–Wallach, *Continuous cohomology, discrete subgroups, and representations of
reductive groups*, 2nd ed., III.7.5, III.7.9 and VII.3.1). It is not the full identification of
topological vector spaces. This file states it and does not prove it. See
`HarrisUnitarySmoothCompletenessStatement.md`. -/

noncomputable section

open MeasureTheory Filter Topology

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.QuotientIntegration

attribute [local instance 100] LieRing.ofAssociativeRing

variable (n : ℕ) (I : Type) [Fintype I] [DecidableEq I] (d : I)

local notation "G¹" => HarrisUnitaryGroup n I d
local notation "𝔤¹" => HarrisUnitaryLieAlgebra n I

local instance smoothCompletenessAddCommGroup (Δ : Subgroup (HarrisUnitaryGroup n I d)) :
    AddCommGroup (harrisUnitarySmoothQuotient n I d Δ) :=
  Submodule.addCommGroup _

/-- Completeness of the smooth functions for the square means of all derivatives: a sequence of
smooth functions `f k` such that, for every word `w = [X₁, …, X_m]` in `𝔤¹`, the classes
`ι(π(X₁) ⋯ π(X_m) f k)` form a Cauchy sequence in `L²`, converges in this sense to a smooth
function `g`: `ι(π(X₁) ⋯ π(X_m) f k) → ι(π(X₁) ⋯ π(X_m) g)` for every word. -/
def HarrisUnitarySmoothCompletenessStatement : Prop :=
  1 < n →
  ∀ (Δ : Subgroup G¹) (_ : DiscreteTopology Δ) (_ : CompactSpace (LeftQuotient Δ))
    (π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ (harrisUnitarySmoothQuotient n I d Δ))
    (_ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (L : HarrisUnitaryQuotientL2 n I d Δ) (f : ℕ → harrisUnitarySmoothQuotient n I d Δ),
    (∀ w : List 𝔤¹, CauchySeq fun k => L.smoothEmbedding ((w.map π).prod (f k))) →
    ∃ g : harrisUnitarySmoothQuotient n I d Δ, ∀ w : List 𝔤¹,
      Tendsto (fun k => L.smoothEmbedding ((w.map π).prod (f k))) atTop
        (𝓝 (L.smoothEmbedding ((w.map π).prod g)))

end Langlands.Shimura
