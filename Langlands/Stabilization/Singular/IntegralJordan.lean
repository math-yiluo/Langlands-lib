import Langlands.Covering.KazhdanPatterson.KPIntegralJordanDecomposition
import Langlands.GroupScheme.IntegralModel.CongruenceNeighborhoodBasisStatement
import Langlands.GroupScheme.Rational.FixedTopology
import Langlands.Galois.Local.SeparableInertiaDefinitions

/-! # Integral topological Jordan parts under geometric conjugation -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Stabilization.Singular
open GroupScheme GaloisPointComparison CharZeroLocalField KazhdanPatterson
  Langlands.AlgebraicGeometry.PointTopology LocalGalois.Separable
set_option autoImplicit false
universe u

/-- An integral element has integral Jordan parts. For any geometric
conjugator, the conjugate is rational integral if and only if both
conjugated parts are rational integral. -/
def IntegralJordanStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (M : IntegralModel ↥𝒪[F] F G),
    let A := CommAlgCat.of F (SeparableClosure F)
    let r := (GaloisPoint.extend F (SeparableClosure F) G).comp
      (rationalCoeffEquiv F G).toMonoidHom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    letI : TopologicalSpace A := sepClosureTopology F
    letI : TopologicalSpace (G.affinePoints A) := G.affinePointsTopologicalSpace A
    let K := M.integralPoints.map r
    ∀ g ∈ M.integralPoints, ∃ s ∈ M.integralPoints, ∃ u ∈ M.integralPoints,
      IsTopologicalJordanDecomposition (residueChar F) g s u ∧
      IsTopologicalJordanDecomposition (residueChar F) (r g) (r s) (r u) ∧
      ∀ x : G.affinePoints A, x⁻¹ * r g * x ∈ K ↔
        x⁻¹ * r s * x ∈ K ∧ x⁻¹ * r u * x ∈ K

end Langlands.Stabilization.Singular
