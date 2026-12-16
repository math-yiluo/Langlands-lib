import Langlands.Ngo.Local.TameQuotient
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! # The field cut out by a prime-to-characteristic inertia representation

Ngô, *Le lemme fondamental pour les algèbres de Lie*, (3.7.3), printed p. 47,
and §5.7, printed p. 102.
-/

set_option autoImplicit false
noncomputable section

universe u v

namespace Langlands.Ngo.Local

variable {K : Type u} [Field K] {W : Type v} [Group W]

/-- The subfield of the chosen separable closure on which the kernel acts trivially. -/
abbrev monodromyField (π : Inertia K →* W) :
    IntermediateField (LaurentSeries K) (GeometricClosure K) :=
  IntermediateField.fixedField π.ker

/-- A finite quotient of order invertible in the constants comes from the Kummer
cover of degree the order of its image. The generator comparison holds for every
primitive rotation at that level. -/
def TameFactorizationStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (G : Type v) [Group G] [Finite G]
    (_hG : (Nat.card G : k) ≠ 0) (π : Inertia k →* G) (_hπ : IsOpen (π.ker : Set (Inertia k))),
    let e := Nat.card π.range
    e ∣ Nat.card G ∧ (e : k) ≠ 0 ∧
    FiniteDimensional (LaurentSeries k) (monodromyField π) ∧
    Module.finrank (LaurentSeries k) (monodromyField π) = e ∧
    (∃ u : GeometricClosure k, u ^ e = parameter k ∧
      monodromyField π = IntermediateField.adjoin (LaurentSeries k) {u} ∧
      ∀ σ : Inertia k, π σ = 1 ↔ σ u = u) ∧
    (∃! f : TameInertia k →* G, f.comp (tameProjection k) = π) ∧
    IsCyclic π.range ∧
    ∀ (σ : Inertia k) (ζ : k), IsPrimitiveRoot ζ e → ActsBy k σ e ζ →
      Subgroup.zpowers (π σ) = π.range ∧ orderOf (π σ) = e

end Langlands.Ngo.Local
