import Langlands.Endoscopy.Tempered.GeometricChartStatement

/-! # Exponential charts and small rational pairs -/

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel Generic Filter
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open scoped _root_.Topology

universe u

/-- At the identity the convergent exponential graph supplies a conjugacy
chart and carries small neighborhoods in both directions. -/
def RationalChartStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom],
    (∃ e : OpenPartialHomeomorph (Space G) (rationalPoints G),
      0 ∈ e.source ∧ e 0 = 1 ∧ (∀ x ∈ e.source, IsLieExponential G x (e x)) ∧
      ConjugacyChart e) ∧
    (∀ U ∈ 𝓝 (0 : Space G), ∀ᶠ g in 𝓝 (1 : rationalPoints G),
      ∃ x ∈ U, IsLieExponential G x g) ∧
    ∀ V ∈ 𝓝 (1 : rationalPoints G), ∀ᶠ x in 𝓝 (0 : Space G),
      ∀ g, IsLieExponential G x g → g ∈ V

end Langlands.Endoscopy.Tempered
