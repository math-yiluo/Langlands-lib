import Langlands.Endoscopy.Tempered.GeometricChartStatement

/-! # Rational points of stable classes under exponentiation -/

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u

/-- Rational points geometrically conjugate to a given group point. -/
def ChartRows.groupClass {F : Type u} [Field F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (g : rationalPoints G) : Set (rationalPoints G) :=
  {h | ∃ a : GeometricLie.Points (SeparableClosure F) G,
    a * twistRationalMap F G g * a⁻¹ = twistRationalMap F G h}

open ChartRows

/-- One exponential pair determines an equivariant bijection on the whole
sets of rational points of the two geometric orbits. Meeting a chart up to
rational conjugacy is equivalent on corresponding classes. -/
def StableExponentialStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (x : Space G) (g : rationalPoints G),
    IsLieExponential G x g →
    (∃ b : stable G (SeparableClosure F) x ≃ groupClass G g,
      (∀ y, IsLieExponential G y.val (b y).val) ∧
      ∀ y z (r : rationalPoints G), r • y.val = z.val ↔
        r * (b y).val * r⁻¹ = (b z).val) ∧
    ∀ e : OpenPartialHomeomorph (Space G) (rationalPoints G),
      (∀ y ∈ e.source, IsLieExponential G y (e y)) →
      ((∀ y ∈ stable G (SeparableClosure F) x, ∃ r : rationalPoints G, r⁻¹ • y ∈ e.source) ↔
        ∀ h ∈ groupClass G g, ∃ r : rationalPoints G, r⁻¹ * h * r ∈ e.target)

end Langlands.Endoscopy.Tempered
