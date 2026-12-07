import Langlands.Global.UnitarySimilitudeInnerTwistCovolumeStatement

/-! # Independence of the order in finite similitude volumes -/

open MeasureTheory

set_option autoImplicit false

namespace Langlands.Global

open Langlands.Shimura.AlgebraInvolution

attribute [local instance] finiteAdelicBorel

/-- For a finite-dimensional nonzero rational algebra with involution, the squared finite
congruence volume times the absolute trace Gram determinant of the Lie lattice has the same
value for any two orders at every sufficiently divisible positive level. The orders are full
lattices and need no stability under the involution. -/
def SimilitudeCongruenceVolumeOrderIndependenceStatement : Prop :=
  ∀ (B : Type) [Ring B] [Nontrivial B] [Algebra ℚ B] [Module.Finite ℚ B]
    (σ : Langlands.Shimura.AlgebraInvolution ℚ B) (μf : Measure σ.FiniteAdelicPoints),
    μf.IsHaarMeasure →
    ∀ Λ₁ Λ₂ : Subring B,
      Λ₁.toAddSubgroup.FG → Submodule.span ℚ (Λ₁ : Set B) = ⊤ →
      Λ₂.toAddSubgroup.FG → Submodule.span ℚ (Λ₂ : Set B) = ⊤ →
      ∃ N₀ : ℕ, 0 < N₀ ∧
        ∀ N : ℕ, 0 < N → N₀ ∣ N →
          ∀ (b₁ : Module.Basis (Fin (Module.finrank ℤ (σ.congruenceLieLattice Λ₁ N))) ℤ
              (σ.congruenceLieLattice Λ₁ N))
            (b₂ : Module.Basis (Fin (Module.finrank ℤ (σ.congruenceLieLattice Λ₂ N))) ℤ
              (σ.congruenceLieLattice Λ₂ N)),
            μf (σ.congruencePoints Λ₁ N) ^ 2 *
                ENNReal.ofReal |((traceGramDet (fun i => (b₁ i : B)) : ℚ) : ℝ)| =
              μf (σ.congruencePoints Λ₂ N) ^ 2 *
                ENNReal.ofReal |((traceGramDet (fun i => (b₂ i : B)) : ℚ) : ℝ)|

end Langlands.Global
