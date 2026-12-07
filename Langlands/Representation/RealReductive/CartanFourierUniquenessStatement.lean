import Mathlib.Topology.Algebra.PontryaginDual
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Fourier uniqueness on groups `C × ℝ^k` with `C` compact

Let `L` be a commutative topological group with a topological group isomorphism
`L ≅ C × ℝ^k`, where `C` is a compact, second countable commutative group whose
continuous unitary characters separate its points (every compact abelian Lie group is
such a group). A continuous function `F : L → ℂ`, integrable for a
Haar measure, whose Fourier coefficients `∫_L F η⁻¹` vanish for every continuous
unitary character `η` of `L`, is zero. This is the injectivity of the Fourier
transform on the continuous functions in `L¹(L)`.

The statement is applied to the `ρ`-cover `H̃ = T̃ × A_H` of a Cartan subgroup in
Harish-Chandra's downward induction over Cartan subgroups (D. Shelstad, *Characters
and inner forms of a quasi-split group over ℝ*, Compositio Math. 39 (1979),
Lemma 5.3, printed pp. 40–41): there `T̃` is compact and `A_H` is a vector group.

Sources: N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988, 7.A.4,
printed pp. 277–281 (harmonic analysis on tori).
-/

universe u v

namespace Langlands.RealReductive

open MeasureTheory

/-- Fourier uniqueness on `L ≅ C × ℝ^k`: if `C` is a compact, second countable
commutative group whose continuous unitary characters separate points, `e : L ≃ₜ* C × ℝ^k` (the vector group
`ℝ^k` written multiplicatively), `μ` a Haar measure on `L` and `F : L → ℂ` continuous
and `μ`-integrable with `∫ F η⁻¹ dμ = 0` for every continuous unitary character `η` of
`L`, then `F = 0`. -/
def CartanFourierUniquenessStatement : Prop :=
  ∀ (L : Type u) [CommGroup L] [TopologicalSpace L] [IsTopologicalGroup L]
    [MeasurableSpace L] [BorelSpace L]
    (C : Type v) [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C]
    [SecondCountableTopology C]
    (k : ℕ) (_e : L ≃ₜ* C × Multiplicative (Fin k → ℝ)),
    (∀ c : C, c ≠ 1 → ∃ χ : PontryaginDual C, χ c ≠ 1) →
    ∀ (μ : Measure L) [μ.IsHaarMeasure] (F : L → ℂ),
      Continuous F → Integrable F μ →
      (∀ η : PontryaginDual L, ∫ x, F x * (((η x)⁻¹ : Circle) : ℂ) ∂μ = 0) →
      F = 0

end Langlands.RealReductive
