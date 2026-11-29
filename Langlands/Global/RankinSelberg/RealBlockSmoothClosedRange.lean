import Langlands.Global.RankinSelberg.RealBlockSmoothSection

/-! # Closed smooth images of real block multipliers with polynomial reciprocals -/

noncomputable section

open Langlands.Archimedean Langlands.LocalFactor.Archimedean
open scoped Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach

open RealBlockFrobeniusMap RealBlockJacquet

private local instance (n : ℕ) (ds : List RealBlock) : NormedAddCommGroup (Carrier n ds) :=
  (closureSubmodule (n := n) ds).normedAddCommGroup

private local instance (n : ℕ) (ds : List RealBlock) : NormedSpace ℂ (Carrier n ds) :=
  (closureSubmodule (n := n) ds).normedSpace

local notation:max "V" n:max ds:max =>
  kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n)
local notation:max "D" r:max ds:max =>
  DerivativeSmoothVectors (matrixModel ℝ (r + 1)) (representation (n := r + 1) ds)

/-- A block multiplier and a reciprocal on its nonzero modes have polynomial growth
in both directions. Then the multiplier has a continuous extension with closed range. -/
def RealBlockSmoothClosedRangeStatement : Prop :=
  ∀ (r : ℕ) (ds es : List RealBlock) (p : ℕ) (ε : ℤ) (σ τ : ℂ) (μ ν : ℤ → ℂ)
    (h : IsBlockFrobData (r + 1) ds es p ε σ μ),
    IsBlockFrobData (r + 1) es ds p ε τ ν →
    (∀ j : ℤ, Even (j - ε) → μ j ≠ 0 → ν j * μ j = 1) →
    ∀ (a b : ℕ) (B C : ℝ), 0 ≤ B → 0 ≤ C →
      (∀ j, ‖μ j‖ ≤ B * (max 1 |(j : ℝ)|) ^ a) →
      (∀ j, ‖ν j‖ ≤ C * (max 1 |(j : ℝ)|) ^ b) →
      ∃ T : D r ds →L[ℂ] D r es, IsClosed (Set.range T) ∧
        ∀ f, T (compactFiniteEquiv ds f).val = (compactFiniteEquiv es (blockFrobMap h f)).val

theorem realBlockSmoothClosedRange : RealBlockSmoothClosedRangeStatement := by
  intro r ds es p ε σ τ μ ν h h' hν a b B C hB hC hμBound hνBound
  obtain ⟨A, hA⟩ := exists_continuous_blockFrobMap_compact h a hB hμBound
  obtain ⟨S, hS⟩ := exists_continuous_blockFrobMap_compact h' b hC hνBound
  change ∀ f, A (compactFiniteEquiv ds f).val =
    (compactFiniteEquiv es (blockFrobMap h f)).val at hA
  change ∀ f, S (compactFiniteEquiv es f).val =
    (compactFiniteEquiv ds (blockFrobMap h' f)).val at hS
  have hfin (f : V (r + 1) ds) :
      blockFrobMap h (blockFrobMap h' (blockFrobMap h f)) = blockFrobMap h f := by
    refine eq_of_blockFourierCoefficient_eq h.lt fun j k hk => ?_
    simp_rw [blockFourierCoefficient_blockFrobMap _ _ hk]
    by_cases hj : Even (j - ε)
    · by_cases hm : μ j = 0
      · simp [hm]
      · rw [← mul_assoc (ν j), hν j hj hm, one_mul]
    · rw [blockFourierCoefficient_eq_zero_of_not_even h.lt h.par f hj k]
      simp
  have hcomp := (denseRange_compactFiniteEquiv (r := r) ds).equalizer
    (A.continuous.comp (S.continuous.comp A.continuous)) A.continuous (funext fun f => by
    change A (S (A (compactFiniteEquiv ds f).val)) = A (compactFiniteEquiv ds f).val
    simp only [hA, hS, hfin])
  have hrange : Set.range A = {y | A (S y) = y} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact congrFun hcomp x
    · intro hy
      exact ⟨S y, hy⟩
  exact ⟨A, hrange ▸ isClosed_eq (A.continuous.comp S.continuous) continuous_id, hA⟩

end Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach
