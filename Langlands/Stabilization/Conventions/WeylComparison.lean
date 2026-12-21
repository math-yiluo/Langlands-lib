import Langlands.Stabilization.Geometric.Admissibility
import Langlands.Endoscopy.SimultaneousTransfer.Source
import Langlands.Endoscopy.Weighted.TwistedUnitIntegral
import Langlands.GroupScheme.Lie.InnerAdjoint

/-! # The generalized Weyl discriminant and the moving determinant -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Conventions

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.Weighted Langlands.Stabilization.Geometric

universe u

/-- Arthur's shifted polynomial convention on the twisted differential. -/
def chartDiscriminant {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (θ : G ≅ G) (x : rationalPoints G) : F :=
  (adjointDifferential θ x - 1).charpoly.trailingCoeff

/-- The semisimple part enters through a commuting nilpotent difference on the
Lie algebra. This includes the semisimple point itself. -/
def WeylComparisonStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G),
    (∀ x : rationalPoints G, chartDiscriminant (Iso.refl G) x = weylDiscriminant hG x) ∧
    ∀ (θ : G ≅ G), FiniteGeometricOuterOrder θ → ∀ s : rationalPoints G,
    TwistedSemisimple θ s →
    let σ := Lie.targetEquiv (adjointAt θ s) F
    chartDiscriminant θ s = movingDet (adjointDifferential θ s) ∧
    chartDiscriminant θ s = twistedDiscriminant F σ ∧
    chartDiscriminant θ s ≠ 0 ∧
    ∀ x : rationalPoints G,
      Commute (adjointDifferential θ s) (adjointDifferential θ x) →
      IsNilpotent (adjointDifferential θ x - adjointDifferential θ s) →
      chartDiscriminant θ x = movingDet (adjointDifferential θ s) ∧
      ∀ [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F],
        (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (chartDiscriminant θ x)) : ℂ) =
          sqrtDiscriminant θ s ∧
        (twistedDiscriminantFactor F σ : ℂ) = sqrtDiscriminant θ s

end Langlands.Stabilization.Conventions
