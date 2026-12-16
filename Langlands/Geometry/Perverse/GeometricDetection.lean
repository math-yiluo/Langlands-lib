import Langlands.Geometry.Perverse.Basic

/-! # Detecting zero objects and isomorphisms by geometric fibres -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

/-- Geometric evaluation detects vanishing and isomorphisms of constructible modules.
On bounded constructible complexes the tests use the fibres of ordinary cohomology. -/
def GeometricDetectionStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X],
    (∀ M : Modules ℓ X, ProEtale.IsConstructibleModuleObject (coeff ℓ X) M →
      (IsZero M ↔ ∀ x : X, IsZero ((fiber ℓ X x).obj M))) ∧
    (∀ (M N : Modules ℓ X) (f : M ⟶ N),
      ProEtale.IsConstructibleModuleObject (coeff ℓ X) M →
      ProEtale.IsConstructibleModuleObject (coeff ℓ X) N →
      (IsIso f ↔ ∀ x : X, IsIso ((fiber ℓ X x).map f))) ∧
    (∀ K : Db ℓ X, IsZero K ↔ ∀ (x : X) (i : ℤ), IsZero ((stalk ℓ X x i).obj K)) ∧
    ∀ (K L : Db ℓ X) (f : K ⟶ L),
      IsIso f ↔ ∀ (x : X) (i : ℤ), IsIso ((stalk ℓ X x i).map f)

end Langlands.Geometry.Perverse
