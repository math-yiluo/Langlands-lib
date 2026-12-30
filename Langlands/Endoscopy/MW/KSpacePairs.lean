import Langlands.Endoscopy.MW.KNorm
import Langlands.Endoscopy.MW.PointNorm
import Langlands.Endoscopy.MW.RationalDiagram

/-! # Corresponding pairs with a common endoscopic twisted space -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer GaloisPointComparison SpaceNorm RootCentre
attribute [local instance] componentAffine componentFiniteType geometricAffine

namespace KSpace
variable (K : KSpace) (i : K.family.Index)
  {H : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffineHom H.X.hom]
  {θ : geometricGroup H ≅ geometricGroup H}
  (N : NormChart (geometricTwist (K.θ i)) θ) (S : EndoscopicSpace N.P (K.θ i) H)

/-- Compare a fixed target with a tagged real source in a reference component. -/
def SpaceMatches (δ : S.Fixed) (p : K.points) : Prop :=
  K.geomPoint i p ∈ image N S δ.val

/-- The rational pairs of the K-space, retaining the source component. -/
abbrev SpacePairs := {z : S.Fixed × K.points //
  K.StronglyRegular z.2 ∧ K.SpaceMatches i N S z.1 z.2}

end KSpace

set_option maxHeartbeats 600000 in
/-- The correspondence with a common target agrees with each pointed chart.
The source fibre is one geometric class whenever it is nonempty. -/
def KSpacePairsStatement : Prop :=
  ∀ (K : KSpace) (i : K.family.Index)
    {H : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffineHom H.X.hom]
    {θ : geometricGroup H ≅ geometricGroup H}
    (N : NormChart (geometricTwist (K.θ i)) θ) (S : EndoscopicSpace N.P (K.θ i) H)
    {ξ : Subgroup.center (SpaceGroup (AlgebraicClosure ℝ) (K.family.component i).G) →*
      Subgroup.center (SpaceGroup (AlgebraicClosure ℝ) H)},
    FiniteGeometricOuterOrder (K.θ i) → N.WeylCompatibility →
    Restriction N.P N.Q (CommGroupScheme.groupHom N.ξ) ξ → S.IsInduced ξ →
    (∀ δ p, (δ, p) ∈ SpaceNorm.D N S ↔
      K.StronglyRegular ⟨i, p⟩ ∧ K.SpaceMatches i N S δ ⟨i, p⟩) ∧
    (∀ δ p, K.SpaceMatches i N S δ p → ∀ q, K.SpaceMatches i N S δ q ↔ K.Conjugate p q) ∧
    (∀ δ p q, K.Stable p q → (K.SpaceMatches i N S δ p ↔ K.SpaceMatches i N S δ q)) ∧
    ∀ x : S.Fixed, ∃ (T : TwistedSpace (rationalPoints H) S.Fixed) (β : H ≅ H)
      (E : NormData (K.θ i) β), S.Restricts T ∧ S.AtPoint x β ∧ AtFixed N S x β E ∧
      (∀ b p, K.SpaceMatches i N S (T.chart x b) p ↔ K.NormMatches i E b p) ∧
      ∃ M : ∀ j, NormData (K.θ j) β,
        (∀ j, NormTransport.Carries (K.comparison j i) (K.shiftPoint j i) E.chart (M j).chart ∧
          (∀ b p, (M j).Related b p ↔ K.SpaceMatches i N S (T.chart x b) ⟨j, p⟩)) ∧
        ∃ e : (Σ j, ChartPairs (M j)) ≃ K.SpacePairs i N S,
          ∀ j (z : ChartPairs (M j)), (e ⟨j, z⟩).val = (T.chart x z.val.1, ⟨j, z.val.2⟩)

end Langlands.Endoscopy.MW
