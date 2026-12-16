import Langlands.AbelianScheme.ChevalleyRanksWellDefined

open CategoryTheory AlgebraicGeometry

universe u

namespace Langlands.AbelianScheme

/-- An upper bound on the generic geometric affine rank spreads to an open neighbourhood. -/
def ChevalleyRankGenericBoundStatement : Prop :=
  ChevalleyRanksWellDefinedStatement.{u} →
  ∀ (R : CommRingCat.{u}) [IsDomain R] [Algebra.FiniteType ℤ R]
    (G : CommGroupScheme (Spec R)), Smooth G.X.hom → GeometricallyConnected G.X.hom →
    ∀ n : ℕ, genericPoint (Spec R) ∈ chevalleyRankLocus G (fun _ t => t ≤ n) →
      ∃ U : (Spec R).Opens, genericPoint (Spec R) ∈ U ∧
        (U : Set (Spec R)) ⊆ chevalleyRankLocus G (fun _ t => t ≤ n)

end Langlands.AbelianScheme
