import Langlands.Stabilization.Geometric.UnipotentRawExpansion
import Langlands.Stabilization.Geometric.UnipotentInduction

/-! # Diagonal tests in the ordinary unipotent expansion -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

/-- Construct the test data for unipotent return from projections at each
level, compatibility of the unit integrals, and ordinary lifts of the
ambient test and one constant term on each proper Levi. -/
def UnipotentDiagonalStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    (R : A.StableLevel p S) (B : UnipotentRawExpansion R.W)
    (P : A.D.UnipotentLifts (B.U B.G)) (Q : R.X.full.D.UnipotentLifts (B.U' B.G))
    (U : ∀ i, (R.X.sub i).D.UnipotentLifts (B.U' (B.sub i)))
    (t : ∀ i, (R.X.sub i).P.tests),
    A.ζ.IsUnipotentPart A.V p →
    R.X.full.EllipticInputs → (∀ i, (R.X.sub i).EllipticInputs) →
    (∀ i, (R.L.levi i).SemisimpleSupport) →
    (∀ γ ∈ A.D.Γunip, P.ProjectsAt A.C (B.a B.G) γ) →
    (∀ γ ∈ R.X.full.D.Γunip, Q.ProjectsAt R.X.full.C (B.b B.G) γ) →
    (∀ i, ∀ γ ∈ (R.X.sub i).D.Γunip, (U i).ProjectsAt (R.X.sub i).C (B.b (B.sub i)) γ) →
    (∀ i y c k, ((U i).rep y).orbitalClass = (R.X.sub i).P.productClass c k →
      (R.X.sub i).P.orbital k (t i) ≠ 0 ∧
      B.unit (B.sub i) B.G y * (R.X.sub i).P.orbital k (t i) =
        R.X.r i k * B.unit (B.sub i) (B.sub i) y) →
    (∀ f : A.T.space, ∃ d : B.Test B.G,
      (∀ x, B.J B.G B.G x d = OrbitalLift.value (P.measure x) f) ∧
      (∀ y, B.J' B.G B.G y d = OrbitalLift.value (Q.measure y) (R.X.full.P.tensor f R.X.unit)) ∧
      ∀ i, ∃ (g : (R.L.levi i).M.T.space) (e : B.Test (B.sub i)),
        (R.L.levi i).constantTerm f g ∧
        (∀ y, B.J' (B.sub i) (B.sub i) y e =
          OrbitalLift.value ((U i).measure y) ((R.X.sub i).P.tensor g (t i))) ∧
        ∀ y, (∑ x, B.ind (B.sub i) B.G y x * B.J B.G B.G x d) =
          ∑ x, B.ind (B.sub i) (B.sub i) y x * B.J (B.sub i) (B.sub i) x e) →
    ∃ T : R.TestData, T.B = B

end Langlands.Stabilization.Geometric
