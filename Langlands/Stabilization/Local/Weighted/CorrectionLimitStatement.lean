import Langlands.Stabilization.Local.Weighted.CorrectionLimit
import Langlands.Stabilization.Local.Weighted.RhoProjectionStatement

/-! # Local constancy of the comparison family for a nonarchimedean field -/

open Classical Filter Topology Langlands.GMFamily Langlands.LocalField
open Langlands.Endoscopy.Weighted.LogGerm

universe u v

namespace Langlands.Stabilization.Local.Weighted

/-- The common singularity cancels on each set of positive multiples. The remaining
family has root bases `|n|_F` and the same prime coefficients near the identity. -/
def CorrectionRegularity : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F],
    let A := residueNormalizedAbsoluteValue F
    (∀ n : ℕ, 0 < n → ∀ᶠ x in 𝓝 (1 : F), rootBase A (x ^ n) = A (n : F) * rootBase A x) ∧
    ∀ {I : Type} [Fintype I] {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E) (indiv : Finset a)
      (χ : a → I → ℤ) (d : a → a),
      let T := (restrictedRoots a R).erase 0
      IndivisibleSystem T indiv →
      (∀ α ∈ T, χ α ≠ 0) →
      (∀ α ∈ indiv, ∀ n : ℕ, 0 < n → n • α ∈ T → χ (n • α) = n • χ α) →
      (∀ α ∈ indiv, ∑ δ ∈ positiveMultiples T α, d δ = 0) →
      let c := fun t => correctionFamily a d (perturbationBase a F χ t)
      let c₁ := correctionFamily a d (multiplicityBase a F indiv)
      let l := 𝓝[offRootWalls R a F χ] (1 : Torus F I)
      l.NeBot ∧ ∀ᶠ t in l,
        (∀ P ∈ parabolics R a, c t P = c₁ P) ∧
        (∀ Q : Finset E, dPrime R a (c t) Q = dPrime R a c₁ Q ∧
          comparisonPrime R a (c t) Q = comparisonPrime R a c₁ Q)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.CorrectionRegularity
