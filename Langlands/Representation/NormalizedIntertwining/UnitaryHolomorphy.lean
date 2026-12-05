import Langlands.Representation.NormalizedIntertwining.Normalized
import Langlands.Representation.Classification.TadicUnitaryStatement

/-!
# Holomorphy of normalized intertwining operators for unitary blocks

Mœglin–Waldspurger (1989), Proposition I.10, p. 639: write each irreducible unitary `π_j`
in Tadić's form `J(δ_1, -b_1, b_1)[v_1] × ⋯ × J(δ_k, -b_k, b_k)[v_k]` with
`-1/2 < v_i < 1/2`, and put `e(π_j) = 2 min_i (1/2 - |v_i|)`. If
`Re(s_i - s_j) > -min_h e(π_h)` for all `i < j`, then `N(σ, π, ·)` is holomorphic at `s` and
`N(σ, π, s) ≠ 0`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open CategoryTheory GeneralLinear HarmonicAnalysis

universe uF uV

/-- MW Proposition I.10. Let `ε ≤ 1` and let every block `π_j` be irreducible, admissible,
unitarizable and isomorphic to a normalized product of Tadić building blocks
(`Classification.IsTadicBuildingBlock`), each a Speh representation (`v = 0`) or a
complementary induction `ν^α u × ν^{-α} u` (`v = ±α`) with `ε ≤ 1 - 2α`; then
`ε ≤ min_h e(π_h)`. If `Re(s_i - s_j) > -ε` for all `i < j`, then `N(σ, π, ·)` is
holomorphic at `s` and its value there is nonzero. -/
def UnitaryHolomorphyStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (N : ℕ) (B : BlockShape N) (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B),
    (∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        IsUnitarizable (π i).representation) →
    ∀ ε : ℝ, ε ≤ 1 →
    (∀ j, letI := F.canonicalTopologicalData.topology
      ∃ (C : BlockShape (B.size j))
        (τ : ∀ k, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (C.size k) F.Carrier)),
        (∀ k,
          (∃ (d : Classification.SpehDatum.{uF, uV} F F.canonicalTopologicalData)
              (S : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear d.degree F.Carrier))
              (h : d.degree = C.size k),
              d.IsSpeh S ∧ Nonempty ((h ▸ S) ≅ τ k)) ∨
            (∃ (d : Classification.SpehDatum.{uF, uV} F F.canonicalTopologicalData)
              (S : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear d.degree F.Carrier))
              (α : ℝ) (h : 2 * d.degree = C.size k),
              d.IsSpeh S ∧ 0 < α ∧ α < (1 / 2 : ℝ) ∧ ε ≤ 1 - 2 * α ∧
                Nonempty ((h ▸ d.complementaryInduced S α) ≅ τ k))) ∧
          Nonempty (π j ≅ (F.canonicalTopologicalData.normalizedProductInductionFunctor C).obj τ)) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
      (∀ i j : Fin B.length, i < j → -ε < (s i - s j).re) →
        IsNormalizedHolomorphicAt F ψ ν σ π s ∧
          ∀ A, IsNormalizedValue F ψ ν σ π s A → A ≠ 0

end Langlands.NormalizedIntertwining
