import Langlands.AbelianScheme.ChevalleyRankDvrSpecialization
import Langlands.AbelianScheme.ChevalleyRankGenericBound

/-! # A criterion for openness of affine rank bounds -/

universe u

open AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- Well-defined ranks, the specialization inequality on traits and generic
spreading over integral affine bases of finite type over the integers imply
openness of affine rank bounds for groups with connected geometric fibres. -/
def ChevalleyRankOpennessReductionStatement : Prop :=
  ChevalleyRanksWellDefinedStatement.{u} →
  ChevalleyRankDvrSpecializationStatement.{u} →
  ChevalleyRankGenericBoundStatement.{u} →
  ∀ (S : Scheme.{u}) (P : CommGroupScheme S),
    Smooth P.X.hom → GeometricallyConnected P.X.hom →
    ∀ n : ℕ, IsOpen (chevalleyRankLocus P fun _ t => t ≤ n)

end Langlands.AbelianScheme
