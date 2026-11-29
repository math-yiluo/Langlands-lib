import Langlands.KTheory.ArchimedeanHilbertSymbol
import Langlands.KTheory.MilnorK2
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Group.Units

/-!
# Moore's theorem for continuous bilinear archimedean Steinberg symbols

Moore, `moore-1968-group-extensions` (SHA-256
`dfd467339cc20e6eb9bd5d3fbdb06ea2fea8efebdeb479ccaaa4a12529a740d4`), Definition 3.1 on
p. 169, the real sign cocycle on p. 170 and Theorem 3.2 on pp. 171–172, read for
bilinear cocycles. The unit groups `ℝˣ` and `ℂˣ` carry Mathlib's topology on units, and
continuity is joint continuity on the product of two copies of the unit group.
-/

namespace Langlands.KTheory

universe u

/-- Moore's archimedean classification of continuous bilinear Steinberg symbols, for
coefficients in a locally compact separable Hausdorff abelian topological group `A`.
A jointly continuous Steinberg symbol on `ℝˣ` with values in `A` is `f` composed with
`realQuadraticHilbertSymbol` for exactly one homomorphism `f : rootsOfUnity 2 ℝ →* A`.
A jointly continuous Steinberg symbol on `ℂˣ` with values in `A` has constant value `1`. -/
def ArchimedeanMooreSymbolStatement : Prop :=
  ∀ (A : Type u) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [T2Space A] [LocallyCompactSpace A] [TopologicalSpace.SeparableSpace A],
    (∀ s : SteinbergSymbol ℝ A, Continuous (fun p : ℝˣ × ℝˣ ↦ s p.1 p.2) →
      ∃! f : rootsOfUnity 2 ℝ →* A, ∀ a b, s a b = f (realQuadraticHilbertSymbol a b)) ∧
    (∀ s : SteinbergSymbol ℂ A, Continuous (fun p : ℂˣ × ℂˣ ↦ s p.1 p.2) →
      ∀ a b, s a b = 1)

end Langlands.KTheory
