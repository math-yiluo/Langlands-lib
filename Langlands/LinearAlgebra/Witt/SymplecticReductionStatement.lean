import Langlands.LinearAlgebra.Witt.Maslov

/-!
# Symplectic reduction of a Lagrangian triple

Fintzen–Kaletha, Appendix A.2, Lemma A.2.6 and Proposition A.2.7.
-/

namespace Langlands.Witt

universe u

/-- Move a subspace to one containing `U` by first intersecting with its perpendicular. -/
def moveTo {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
    (η : LinearMap.BilinForm k V) (U W : Submodule k V) : Submodule k V :=
  (W ⊓ U.orthogonalBilin η) ⊔ U

/-- Orthogonal complements commute with moving to `U`. The quotient inherits
its symplectic form and its Lagrangians. If `U` lies in the sum of the three
pairwise intersections, both steps preserve the Maslov class. -/
def SymplecticReduction : Prop :=
  ∀ (k : Type u) [Field k] [Invertible (2 : k)]
    (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (η : LinearMap.BilinForm k V), η.IsAlt → η.Nondegenerate →
    ∀ (U : Submodule k V),
      let A := U.orthogonalBilin η
      let S := U.comap A.subtype
      let F := moveTo η U
      let R := fun L => ((F L).comap A.subtype).map S.mkQ
      let T := fun (L M N : Submodule k V) => IsLagrangian η L ∧ IsLagrangian η M ∧
        IsLagrangian η N ∧ U ≤ (L ⊓ M) ⊔ (M ⊓ N) ⊔ (N ⊓ L)
      (∀ L M N, T L M N → U ≤ A) ∧
      (U ≤ A →
        (∀ W, (F W).orthogonalBilin η = F (W.orthogonalBilin η)) ∧
        ∃ θ : LinearMap.BilinForm k (A ⧸ S),
          (∀ x y : A, θ (S.mkQ x) (S.mkQ y) = η x y) ∧ θ.IsAlt ∧ θ.Nondegenerate ∧
          (∀ L, IsLagrangian η L → IsLagrangian η (F L) ∧ IsLagrangian θ (R L)) ∧
          ∀ L M N, T L M N →
            maslov η L M N = maslov η (F L) (F M) (F N) ∧
            maslov η (F L) (F M) (F N) = maslov θ (R L) (R M) (R N))

end Langlands.Witt
