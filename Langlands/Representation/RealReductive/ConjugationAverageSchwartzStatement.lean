import Langlands.Representation.RealReductive.ConstantTerm
import Langlands.Representation.RealReductive.Schwartz

/-!
# The `K`-conjugation average on the Schwartz space

The average `f̄(x) = ∫_K f(k x k⁻¹) dk` of a function on `⁰G` over conjugation by the maximal
compact subgroup `K` (Wallach 1988, 7.4.4 (1), printed p. 245) maps the Harish-Chandra Schwartz
space `𝒞(⁰G)` continuously into itself: each Schwartz seminorm of `f̄` is bounded by a finite sum
of Schwartz seminorms of `f`.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open RealReductiveGroup
open scoped ENNReal NNReal

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

/-- **The `K`-conjugation average is continuous on the Schwartz space** (the average of
Wallach 1988, 7.4.4 (1), printed p. 245, on the space `𝒞(⁰G)` of Knapp 1986, §XII.4, printed
p. 450). For Iwasawa coordinates `d` of `R` and `f̄ = R.conjugationAverage f`:

(a) `f̄` lies in the Schwartz space `R.schwartzSpace d` whenever `f` does;

(b) for all derivative words `left`, `right` on `Lie(⁰G)` and `r ≥ 0` there are `C ≥ 0` and
finitely many words `left' i`, `right' i` and weights `s i` such that for every Schwartz
function `f`
`ν_{left, right, r}(f̄) ≤ C Σ_i ν_{left' i, right' i, s i}(f)`,
where `ν = schwartzDerivativeSeminorm d`. -/
def ConjugationAverageSchwartzStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G) (d : R.IwasawaCoordinates),
    (∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f → R.schwartzSpace d (R.conjugationAverage f)) ∧
    ∀ (left right : List R.zeroGroupLieAlgebra) (r : ℝ), 0 ≤ r →
      ∃ (C : ℝ≥0) (n : ℕ) (left' right' : Fin n → List R.zeroGroupLieAlgebra) (s : Fin n → ℝ),
        ∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f →
          schwartzDerivativeSeminorm d left right r (R.conjugationAverage f) ≤
            (C : ℝ≥0∞) * ∑ i, schwartzDerivativeSeminorm d (left' i) (right' i) (s i) f

end Langlands.RealReductive

end
