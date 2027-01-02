import Langlands.Endoscopy.Tempered.StableExponentialStatement
import Langlands.Endoscopy.Weighted.LieOrbitFactor

/-! # Rational adjoint symmetries of an exponential chart -/

namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel Tempered.ChartRows Filter
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open scoped _root_.Topology

universe o

set_option maxHeartbeats 900000 in
/-- A geometric point with central Galois differences acts on the rational
chart and permutes the rational orbits of any stable Lie class. -/
def AdjointLiftStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ e : OpenPartialHomeomorph (Space G) (rationalPoints G),
      0 ∈ e.source → e 0 = 1 → (∀ x ∈ e.source, IsLieExponential G x (e x)) →
      let K := SeparableClosure F
      let j := twistRationalMap F G
      let V := fun x => (GeometricLie.extend K G x).val
      ∀ t : LieOrbitFactor.adjointLifts (K ≃ₐ[F] K) (GeometricLie.Points K G),
        ∃ (c : rationalPoints G ≃ₜ* rationalPoints G) (E : Space G ≃L[F] Space G),
          (∀ g, j (c g) = t.val * j g * t.val⁻¹) ∧
          (∀ x, V (E x) = adjoint G K t.val (V x)) ∧
          (∀ (g : rationalPoints G) x, E (g • x) = c g • E x) ∧
          (∀ᶠ g in 𝓝 (1 : rationalPoints G), E (e.symm g) = e.symm (c g)) ∧
          (∀ p y, c y ∈ groupClass G p ↔ y ∈ groupClass G p) ∧
          ∀ (x : Space G) {O : Type o} [Fintype O] (y : O → Space G),
            LieOrbitRepresentatives (rationalPoints G) (stable G K x) y →
            ∃ σ : Equiv.Perm O, ∀ r s, σ r = s ↔ ∃ h : rationalPoints G, E (y r) = h⁻¹ • y s

end Langlands.Endoscopy.Generic

#check Langlands.Endoscopy.Generic.AdjointLiftStatement
