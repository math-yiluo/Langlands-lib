import Langlands.Geometry.Perverse.WeilWeights
import WeilConjectures.WeilSheaf.Cohomology

/-! # Weights and separation for geometric cohomology -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

/-- A lower weight bound on the eigenvalues of geometric Frobenius. -/
def FrobeniusWeightGE {ℓ : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ →+* ℂ)
    (q : ℕ) (w : ℝ) (M : FrobeniusModule.{u, 0} (PadicAlgCl ℓ)) : Prop :=
  ∀ α, M.frobeniusEnd.HasEigenvalue α → (q : ℝ) ^ (w / 2) ≤ ‖ι α‖

/-- Verdier duality on cohomology, upper and lower bounds with the degree correction,
weight separation on maps into ordinary cohomology, and purity in the proper case. -/
def CohomologyWeightsStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
    (K : WeilComplex k ℓ X) (i : ℤ),
    Nonempty (((weilDual K).compactlySupportedCohomology (-i)).Equiv (K.cohomology i).dual) ∧
    ∀ (ι : PadicAlgCl ℓ →+* ℂ) (w : ℝ),
      (K.IsMixedOfWeightsAtMost ι w →
        (K.compactlySupportedCohomology i).HasWeightsAtMost ι (Nat.card k) (w + i)) ∧
      (WeilWeightGE ι w K →
        let N := K.cohomology i
        FrobeniusWeightGE ι (Nat.card k) (w + i) N ∧
        (0 < w + i → ∀ x, N.frobenius x = x → x = 0) ∧
        ∀ (M : FrobeniusModule.{u + 1, 0} (PadicAlgCl ℓ)) (v : ℝ),
          M.HasWeightsAtMost ι (Nat.card k) v → v < w + i →
          ∀ g : M.carrier →ₗ[PadicAlgCl ℓ] N.carrier,
            (∀ x, g (M.frobenius x) = N.frobenius (g x)) → g = 0) ∧
      (∀ [IsProper (X ↘ Spec (.of k))], WeilPure ι w K →
        (K.cohomology i).IsPureOfWeight ι (Nat.card k) (w + i))

end Langlands.Geometry.Perverse
