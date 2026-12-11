import Langlands.Representation.RealReductive.ConstantTerm
import Langlands.Representation.RealReductive.Schwartz
import Langlands.Representation.RealReductive.LeviGroup

/-!
# Continuity of the constant term of the `K`-conjugation average

Harish-Chandra's theorem that the constant term along a parabolic pair `P = MAN` maps the
Schwartz space of `G` continuously into the Schwartz space of the Levi factor `MA` (Wallach
1988, 7.2.1, Theorem (2), printed p. 231), stated for the constant term of the average
`f̄(x) = ∫_K f(k x k⁻¹) dk` of a Schwartz function `f` on `⁰G` over conjugation by `K`, the
function to which the invariant integral of a θ-stable Cartan subgroup is reduced (Wallach 1988,
7.4.8–7.4.10, printed pp. 248–250).

The Library's Schwartz spaces live on zero groups, and the Levi slice `MA ∩ ⁰G` on which the
constant term `φ = (f̄)^P` is defined is the product of the zero group `⁰(MA) = M` of the Levi
group `P.leviGroup` with `A₀ = exp(𝔞 ∩ ⁰𝔤)`. The statement therefore describes `φ` through
its slices `m ↦ φ(m exp Y)` on `M`, for `Y ∈ 𝔞 ∩ ⁰𝔤`, and their derivatives in `Y`.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory RealReductiveGroup
open scoped ContDiff ENNReal NNReal

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

/-- **Continuity of the constant term of the `K`-conjugation average** (Harish-Chandra; Wallach
1988, 7.2.1, Theorem (2), printed p. 231, applied to the average over `K`-conjugation of 7.4.4
(1), printed p. 245). Let `P = MAN` be a parabolic pair of `R`, `L = MA = P.leviGroup` its Levi
group with zero group `⁰L = M`, `dN` a Haar measure of `N`, and for `f : ⁰G → ℂ` let
`φ_f = (f̄)^P` be the constant term (`ParabolicPair.constantTerm`) of the `K`-conjugation
average `f̄` (`RealReductiveGroup.conjugationAverage`), a function on the Levi slice
`MA ∩ ⁰G`. For `Y ∈ 𝔞₀ = 𝔞 ∩ ⁰𝔤` (`ParabolicPair.splitZeroPart`), `k ∈ ℕ` and
`v ∈ 𝔞₀^k`, write `u_{f,k,v,Y}(m) = D^k_Y [Y' ↦ φ_f(m exp Y')](v)` for `m ∈ ⁰L`, the `k`-th
derivative in the `𝔞₀`-direction at `m exp Y` (`m` and `exp Y` mapped into the Levi slice by
`ParabolicPair.leviZeroToSlice` and `ParabolicPair.splitZeroExp`). Then, for every Schwartz
function `f` on `⁰G`:

(a) `φ_f` is smooth on the Levi slice, in the charts `(X, Y) ↦ m exp X exp Y` with
`X ∈ Lie(⁰L)` and `Y ∈ 𝔞₀`;

(b) every `u_{f,k,v,Y}` lies in the Schwartz space `𝒞(⁰L)` of the Levi group;

(c) for all `k`, `v`, derivative words `left`, `right` on `⁰L` and `r ≥ 0`, one finite sum of
Schwartz seminorms of `f` bounds `(1 + σ(exp Y))^r` times the seminorm of `u_{f,k,v,Y}` with
words `left`, `right` and weight `(1 + σ_L)^r`, uniformly in `Y` and `f`: the continuity of
`f ↦ φ_f` from `𝒞(⁰G)` into the Schwartz space of `MA ∩ ⁰G = ⁰L × A₀`. -/
def ConstantTermContinuityStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    (d : R.IwasawaCoordinates) (dL : P.leviGroup.IwasawaCoordinates)
    [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
    (μN : Measure P.nilradicalSubgroup) [μN.IsHaarMeasure],
    -- (a) smoothness on the Levi slice
    (∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f →
      ∀ (m : P.leviGroup.zeroGroup) (Y : P.splitZeroPart),
        ContDiffAt ℝ ∞ (fun p : P.leviGroup.zeroGroupLieAlgebra × P.splitZeroPart =>
          P.constantTerm μN (R.conjugationAverage f)
            (P.leviZeroToSlice (m * P.leviGroup.zeroGroupExp p.1) * P.splitZeroExp p.2)) (0, Y)) ∧
    -- (b) the `𝔞₀`-derivatives of the slices are Schwartz functions on `⁰L`
    (∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f →
      ∀ (k : ℕ) (w : Fin k → P.splitZeroPart) (Y : P.splitZeroPart),
        P.leviGroup.schwartzSpace dL (fun m : P.leviGroup.zeroGroup =>
          iteratedFDeriv ℝ k (fun Y' : P.splitZeroPart =>
            P.constantTerm μN (R.conjugationAverage f)
              (P.leviZeroToSlice m * P.splitZeroExp Y')) Y w)) ∧
    -- (c) continuity: weighted seminorm bounds uniform in `Y`
    (∀ (k : ℕ) (w : Fin k → P.splitZeroPart) (left right : List P.leviGroup.zeroGroupLieAlgebra)
        (r : ℝ), 0 ≤ r →
      ∃ (C : ℝ≥0) (n : ℕ) (left' right' : Fin n → List R.zeroGroupLieAlgebra) (s : Fin n → ℝ),
        ∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f → ∀ Y : P.splitZeroPart,
          ENNReal.ofReal ((1 + R.cartanLength ((P.splitZeroExp Y : R.zeroGroup) : G)) ^ r) *
              schwartzDerivativeSeminorm dL left right r (fun m : P.leviGroup.zeroGroup =>
                iteratedFDeriv ℝ k (fun Y' : P.splitZeroPart =>
                  P.constantTerm μN (R.conjugationAverage f)
                    (P.leviZeroToSlice m * P.splitZeroExp Y')) Y w) ≤
            (C : ℝ≥0∞) * ∑ i, schwartzDerivativeSeminorm d (left' i) (right' i) (s i) f)

end Langlands.RealReductive

end
