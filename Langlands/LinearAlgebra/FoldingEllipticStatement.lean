import Langlands.LinearAlgebra.DominantTriangularInvariants

/-! # Elliptic counts under a based automorphism -/

namespace Langlands.LinearAlgebra

open DominantTriangular

/-- The twisted and folded elliptic proportions agree, relative to the fixed
central directions in the ambient integral representation. -/
def FoldingEllipticStatement : Prop :=
  ∀ (ι M N : Type*) [Finite ι] [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) [P.IsReduced] (b : P.Base)
    (θ : M ≃ₗ[ℤ] M) (σ : Equiv.Perm ι),
    (∀ i, θ (P.root i) = P.root (σ i)) →
    (∀ i x, P.coroot' (σ i) (θ x) = P.coroot' i x) →
    (∀ i, σ i ∈ b.support ↔ i ∈ b.support) →
    let W := reflectionGroup P
    let F := W ⊓ Subgroup.centralizer {θ}
    let Z := {x : M | θ x = x ∧ ∀ i ∈ b.support, P.coroot' i x = 0}
    Nat.card {w : M ≃ₗ[ℤ] M | w ∈ W ∧ {x : M | w (θ x) = x} = Z} * Nat.card F =
      Nat.card {w : M ≃ₗ[ℤ] M | w ∈ F ∧ {x : M | θ x = x ∧ w x = x} = Z} * Nat.card W

end Langlands.LinearAlgebra
