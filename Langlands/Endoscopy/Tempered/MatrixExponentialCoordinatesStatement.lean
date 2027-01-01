import Langlands.Endoscopy.LieKernel.Comparison
import Langlands.Endoscopy.Weighted.LocalExponential
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! # Matrix coordinates for the rational Lie exponential -/

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel NormedSpace Filter
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open scoped _root_.Topology _root_.Matrix.Norms.Elementwise

set_option backward.isDefEq.respectTransparency false

/-- The bracket and exponential in the defining representation, transport of
a rational exponential chart and local agreement with any other choice. -/
def MatrixExponentialCoordinatesStatement : Prop :=
  ∀ {F Idx : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Fintype Idx] [DecidableEq Idx]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (ρ : MatrixRepresentation G Idx)
    {H : Subgroup (Matrix Idx Idx F)ˣ} {Z : Submodule F (Matrix Idx Idx F)}
    (b : rationalPoints G ≃ₜ* H) (L : Space G ≃L[F] Z),
    (∀ g, (b g).val = ρ.rationalMatrix g) →
    (∀ y, (L y).val = ρ.tangentMatrix F y.toMul) →
    (∀ y z, (L ⁅y, z⁆).val = (L y).val * (L z).val - (L z).val * (L y).val) ∧
    (∀ y g, IsLieExponential G y g → (b g).val.val = exp (L y).val) ∧
    (∀ u : OpenPartialHomeomorph (Space G) (rationalPoints G),
      0 ∈ u.source → (∀ y ∈ u.source, IsLieExponential G y (u y)) →
      ∃ e : OpenPartialHomeomorph Z H, (∀ y, b (u y) = e (L y)) ∧
        (∀ y, L y ∈ e.source ↔ y ∈ u.source) ∧
        0 ∈ e.source ∧ e 0 = 1 ∧ (∀ z ∈ e.source, (e z).val.val = exp z.val)) ∧
    ∀ (v : Space G → rationalPoints G) (e : OpenPartialHomeomorph Z H),
      (∀ᶠ y in 𝓝 (0 : Space G), IsLieExponential G y (v y)) →
      0 ∈ e.source → (∀ z ∈ e.source, (e z).val.val = exp z.val) →
      ∀ᶠ y in 𝓝 (0 : Space G), b (v y) = e (L y)

end Langlands.Endoscopy.Tempered
