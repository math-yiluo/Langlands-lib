import Langlands.Endoscopy.LieKernel.Comparison
import Langlands.Endoscopy.Tempered.SplitOrbitScalingStatement
import Langlands.Endoscopy.Tempered.EvenPowerFrameStatement
import Langlands.Endoscopy.Generic.EvenOrbit
import Langlands.GroupScheme.FormIsometry
import Langlands.GroupScheme.MatrixRepresentationRationalPoints
import Langlands.GroupScheme.Lie.RepresentationDifferential

/-! # Topological matrix coordinates and regular orbit representatives -/

namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie LieKernel
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open scoped _root_.Matrix.Norms.Elementwise

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

/-- In the rational point topology the matrix realizations intertwine the
adjoint actions. Representatives of a regular stable class give one matrix
representative per orbit in the full invariant fiber. -/
def ClassicalCoordinatesStatement : Prop :=
  ∀ {F K : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K],
    let compare := fun (Idx B : Type) [Fintype Idx] [DecidableEq Idx]
        (H : Subgroup (Matrix Idx Idx F)ˣ) (Z : Submodule F (Matrix Idx Idx F))
        [MulAction H Z] (χ : Z → B)
        (G : GroupScheme (Spec (CommRingCat.of F))) (ρ : MatrixRepresentation G Idx) =>
      ∃ (_ha : IsAffineHom G.X.hom) (_ht : LocallyOfFiniteType G.X.hom),
        ∃ (b : rationalPoints G ≃ₜ* H) (L : Space G ≃L[F] Z),
          (∀ g, (b g).val = ρ.rationalMatrix g) ∧
          (∀ y, (L y).val = ρ.tangentMatrix F y.toMul) ∧
          (∀ g : rationalPoints G, ∀ y, L (g • y) = b g • L y) ∧
          ∀ x, Regular G x →
            (∀ y, χ (L y) = χ (L x) ↔ y ∈ stable G K x) ∧
            ∀ {s : ℕ} (X : Fin s → Space G),
              LieOrbitRepresentatives (rationalPoints G) (stable G K x) X →
              (∀ j, Regular G (X j)) →
              0 < s ∧ (∀ j, χ (L (X j)) = χ (L x)) ∧
              (∀ j, ∃ p : Polynomial F, p.Separable ∧ Polynomial.aeval (L (X j)).val p = 0) ∧
              ∀ z, χ z = χ (L x) → ∃! j, ∃ h : H, h⁻¹ • L (X j) = z
    let model := fun (Idx B : Type) [Fintype Idx] [DecidableEq Idx]
        (J : Matrix Idx Idx F) (sl : Prop) [Decidable sl]
        (H : Subgroup (Matrix Idx Idx F)ˣ) (Z : Submodule F (Matrix Idx Idx F))
        [MulAction H Z] (χ : Z → B) =>
      compare Idx B H Z χ (FormIsometry.groupScheme (R := CommRingCat.of F) J sl)
        (FormIsometry.inclusion (R := CommRingCat.of F) J sl)
    (∀ (a : SplitBC.Family) (n : ℕ),
      letI := SplitBC.adjointAction a n F
      model (SplitBC.Index a n) (Fin n → F) (SplitBC.gram a n F) (a = .oddSO)
        (SplitBC.points a n F) (SplitBC.lieSpace a n F)
        (fun x j => (x.val ^ (2 * j.val + 2)).trace)) ∧
    ∀ (m : ℕ) (d : Fˣ),
      letI := Generic.evenAdjoint m d
      model (EvenOrthogonal.Index m) (Option (Fin m) → F) (EvenOrthogonal.gram m d) True
        (Generic.evenPoints m d) (EvenOrthogonal.lieSpace m d) EvenOrthogonal.evenInvariant

end Langlands.Endoscopy.Tempered
