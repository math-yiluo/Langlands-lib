import Langlands.Endoscopy.Classification.LocalPrincipalNormRows
import Langlands.Endoscopy.SimultaneousTransfer.LeviCoordinates

/-! # Rational Levi coordinates for the ambient orbit normalization -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GroupScheme SimultaneousTransfer
open scoped PointInstances
universe u g r

/-- An orbit carries the square root of the moving discriminant at a
rational representative in the same twisted conjugacy class. -/
def OrbitModel.Normalizes {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {α : G ≅ G} {A : LocalGroup.{g}} {θ : MulAut A.X}
    (B : OrbitModel A θ α) (x : Orbit A θ) : Prop :=
  ∃ p : rationalPoints G, (x.discriminant : ℂ) = sqrtDiscriminant α p ∧
    ∃ g : A.X, x.point = (TwistedSpace.ofAut θ).conj g (B.e.symm p)

/-- Transport the half modulus and Jacobian to the analytic chart.
The discriminant quotient is constant under a central translation in
the rational Levi when both points are toral. -/
def LeviRatioStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
    {α : G ≅ G} {β : M ≅ M} (L : LeviCoordinates α β)
    {A : LocalGroup.{g}} {I : LocalGroup.{r}} {θ : MulAut A.X} {τ : MulAut I.X}
    [SecondCountableTopology A.X] (B : OrbitModel A θ α) (D : Descent A θ I τ),
    Continuous B.e → Continuous B.e.symm →
    (∀ g : A.X, g ∈ D.chart.U ↔ B.e g ∈ L.chart.U) →
    (∀ (m : I.X) (y : rationalPoints M), B.e (D.chart.j m) = L.chart.j y → L.Toral y →
      D.chart.root m = L.chart.root y ∧ D.chart.Jacobian m (L.jac y)) ∧
    ∀ (m m' : I.X) (y c : rationalPoints M) (x x' : Orbit A θ),
      c ∈ (center M).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F)))) →
      B.e (D.chart.j m) = L.chart.j y → B.e (D.chart.j m') = L.chart.j (c * y) →
      L.Toral y → L.Toral (c * y) →
      x.point = D.chart.j m → x'.point = D.chart.j m' →
      B.Normalizes x → B.Normalizes x' →
      ∀ a b : ℝ≥0, D.chart.Jacobian m a → D.chart.Jacobian m' b →
        x.discriminant * D.chart.root m' * b = x'.discriminant * D.chart.root m * a

end Langlands.Endoscopy.Classification.PrincipalCuts
