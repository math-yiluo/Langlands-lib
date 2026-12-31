import Langlands.Stabilization.Descent.LevelComparison
import Langlands.Endoscopy.TwistedTransferFactor.DualChart

/-! # The root tests at omitted places in MW VII.1.7 -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open Global GroupScheme StableParameters GeometricCoefficients Input.Parameters
open StableCorrespondence Endoscopy.TwistedTransferFactor

universe u

namespace DescentRootPlaces

attribute [local instance] StableCorrespondence.affine

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

/-- Evaluate an ordinary root character over the geometric local field. -/
def evaluate {K : Type} [Field K] {T : CommGroupScheme (Spec (CommRingCat.of K))}
    (χ : characterLattice T) (t : rationalPoints T.toGrp) : Kˣ :=
  Gm.affineUnitsEquiv (CommRingCat.of K) (CommAlgCat.of K K)
    (GaloisPointComparison.rationalCoeffEquiv K (Gm (Spec (CommRingCat.of K))).toGrp
      (rationalPoints.map (CommGroupScheme.groupHom χ) t))

variable {A B : Input F V} {P : A.Parameters} {Q : B.Parameters}
  (R : P.Outside) (U : Q.Outside) (v : FinitePlace F)
  (f : Change (U.target v) (R.target v))

/-- A pinned quotient over the local algebraic closure. `source` and `target`
identify the two parameter tori in the directions used in lifting a point.
The character identity has a doubled option only for types two and three. -/
structure Chart where
  D : StableCorrespondence.Data (atCompletion A.X.space (.inr v)) (atCompletion B.X.space (.inr v))
  source : rationalPoints D.chart.P.torus.toGrp ≃* (R.target v).T
  target : (U.target v).T ≃* rationalPoints D.chart.Q.torus.toGrp
  lift : ∀ t e s, D.chart.ξPoints s = target t → ∃ a,
    (R.target v).present (source s) a = f.torus ((U.target v).present t e)
  ambient : D.chart.P.rootIndex → (R.target v).Root
  child : (U.target v).Root → D.chart.Q.rootIndex
  ambient_eq : ∀ i s, (R.target v).norm (ambient i) (source s) = rootNorm D.chart s i
  child_eq : ∀ j t, (U.target v).norm j t =
    evaluate (D.chart.Q.rootDatum.root (child j)) (target t)
  ordinary : ∀ j, ¬ (U.typeTwo v j ∨ (U.target v).typeThree j)
  pull : ∀ j, ∃ i,
    D.chart.ξ ≫ D.chart.Q.rootDatum.root (child j) = orbitRoot D.chart i ∨
    (R.typeTwo v (ambient i) ∨ (R.target v).typeThree (ambient i)) ∧
    D.chart.ξ ≫ D.chart.Q.rootDatum.root (child j) = orbitRoot D.chart i + orbitRoot D.chart i

variable {S : System.{u} F V}

def Charts {P : S.Parameters} {R : P.Places} (L : P.OutsideChanges R) : Prop :=
  ∀ i j v h, Nonempty (Chart (R i) (R (S.child i j).val) v (L.norm i j v h))

end DescentRootPlaces

/-- Pull the three unit tests through the actual local torus maps and
transport the resulting inclusion back to the global parameters. -/
def DescentRootPlacesStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {S : System.{u} F V}
    (P : S.Parameters) (R : P.Places) (L : P.OutsideChanges R),
    DescentRootPlaces.Charts L → P.RootComparison R ∧
    (System.Parameters.ParameterPlacesStatement.{u} → ∀ i j y,
      (R i).Good ((P.norm i j).onStab y) → (R (S.child i j).val).Good y)

end Langlands.Stabilization.Descent
