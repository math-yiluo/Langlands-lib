import Langlands.Representation.RealReductive.IntegratedOperator
import Langlands.Representation.RealReductive.Regular

/-!
# Regular character functions on `⁰G`

A function `Θ : ⁰G → ℂ` is a regular character function of a Hilbert representation `π`,
for a character `χ` of the split component `A_G` and a measure `μ` on `⁰G`, when it is
continuous on the regular elements of `⁰G` and, for every `f ∈ TestFunction R χ` (smooth
functions on `G` with `f (a g) = χ(a) f(g)` for `a ∈ A_G`, whose restrictions to `⁰G` have
compact support), the product `f Θ` is `μ`-integrable on `⁰G` and `π` has the trace
`∫_{⁰G} f Θ dμ` at `f`, the operator being integrated over `⁰G` against `μ`. This is the
form of a character given by a locally integrable function (Knapp 1986, §X.1, p. 333, and
Theorem 10.36, p. 372). The tests covariant under `A_G` by `χ`, for representations with
`A_G`-character `χ⁻¹`, follow the inverse-character convention of Clozel–Delorme (1985),
remark on p. 387, with the split component `A_G` in place of the centre.
-/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- **A regular character function** of the Hilbert representation `π`, for the character
`χ` of the split component `R.splitComponent` and the measure `μ` on `⁰G = R.zeroGroup`
(Knapp 1986, §X.1, p. 333, and Theorem 10.36, p. 372): `Θ : ⁰G → ℂ` is continuous on the
elements `g` of `⁰G` with `R.IsRegular g`; for every `f ∈ TestFunction R χ` the function
`g ↦ f g * Θ g` is `μ`-integrable on `⁰G`; and for every such `f` the representation has
the trace `∫_{⁰G} f Θ dμ` at `f` on `⁰G` (`HasTraceOn`). -/
def IsRegularCharacterFunction (π : HilbertRepresentation.{v, w} G)
    (χ : R.splitComponent →* ℂˣ) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) (Θ : R.zeroGroup → ℂ) : Prop :=
  ContinuousOn Θ {g : R.zeroGroup | R.IsRegular (g : G)} ∧
    (∀ f ∈ TestFunction R χ, Integrable (fun g : R.zeroGroup => f (g : G) * Θ g) μ) ∧
    ∀ f ∈ TestFunction R χ,
      HasTraceOn π.action R.zeroGroup μ f (∫ g : R.zeroGroup, f (g : G) * Θ g ∂μ)

end Langlands.RealReductive
