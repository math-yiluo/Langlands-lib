import Langlands.Endoscopy.MW.KCentre
import Langlands.Endoscopy.MW.KStable
import Langlands.Endoscopy.MW.NormTransport

/-! # The common geometric correspondence of a real K-space -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer
attribute [local instance] componentAffine componentFiniteType geometricAffine

/-- Rational corresponding pairs, with the source strongly regular. -/
abbrev ChartPairs {G H : GroupScheme (Spec (CommRingCat.of ℝ))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H} (N : NormData α θ) :=
  {z : rationalPoints H × rationalPoints G // TwistedSemisimple θ z.1 ∧
    Nonempty (RegularModel α z.2) ∧ N.Related z.1 z.2}

namespace KSpace
variable (K : KSpace) (i : K.family.Index)

/-- A rational point of the disjoint union viewed geometrically in component `i`. -/
def geomPoint (p : K.points) : rationalPoints (geometricGroup (K.family.component i).G) :=
  (baseChangeBasePointsEquiv (barSpec ℝ).hom _).symm (K.transfer i p)

variable {H : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffineHom H.X.hom] {θ : H ≅ H}
  (N : NormData (K.θ i) θ)

/-- Matching tested in one component using the frame. -/
def NormMatches (δ : rationalPoints H) (p : K.points) : Prop :=
  N.chart.Related (baseChangeBasePoint (toAlgebraicClosure ℝ) H δ) (K.geomPoint i p)

/-- Corresponding pairs defined using a single geometric comparison. -/
abbrev NormPairs := {z : rationalPoints H × K.points // TwistedSemisimple θ z.1 ∧
  K.StronglyRegular z.2 ∧ K.NormMatches i N z.1 z.2}

end KSpace

/-- The source fibre of a match is a geometric K-space conjugacy class.
Transporting a single chart to all components realizes the disjoint union
of the sets of rational corresponding pairs. -/
def KNormStatement : Prop :=
  ∀ (K : KSpace) (i : K.family.Index) {H : GroupScheme (Spec (CommRingCat.of ℝ))}
    [IsAffineHom H.X.hom] {θ : H ≅ H} (N : NormData (K.θ i) θ),
    (∀ δ p, K.NormMatches i N δ p → ∀ q, K.NormMatches i N δ q ↔ K.Conjugate p q) ∧
    (∀ δ p q, K.Stable p q → (K.NormMatches i N δ p ↔ K.NormMatches i N δ q)) ∧
    ∃ D : ∀ j, NormData (K.θ j) θ,
      (∀ j, NormTransport.Carries (K.comparison j i) (K.shiftPoint j i) N.chart (D j).chart ∧
        (D j).det = N.det ∧ (∀ δ, (D j).Strong δ ↔ N.Strong δ) ∧
        (∀ δ p, K.NormMatches j (D j) δ p ↔ K.NormMatches i N δ p) ∧
        (∀ δ x, (D j).Related δ x ↔ K.NormMatches i N δ ⟨j, x⟩)) ∧
      ∃ e : (Σ j, ChartPairs (D j)) ≃ K.NormPairs i N,
        ∀ j z, (e ⟨j, z⟩).val = (z.val.1, ⟨j, z.val.2⟩)

end Langlands.Endoscopy.MW
