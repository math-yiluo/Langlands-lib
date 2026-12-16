import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Basic
import StacksFrontier.AlgebraicGeometry.Properties.Normal

/-!
# Normalizations of reduced curves, allowing several components
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace Langlands.AlgebraicGeometry

/-- A finite map from a normal scheme that is an isomorphism over an open
whose inverse image is dense and which is itself dense. In applications the
target is a reduced curve of finite type over a field. -/
def IsCurveNormalization {Y Z : Scheme.{u}} (ξ : Z ⟶ Y) : Prop :=
  IsFinite ξ ∧ IsNormal Z ∧
    ∃ U : Y.Opens, Dense (U : Set Y) ∧ Dense (ξ ⁻¹' (U : Set Y)) ∧ IsIso (ξ ∣_ U)

/-- The finite birational description, the lifting property for maps dominant
on each component, and uniqueness over the target. -/
def CurveNormalizationStatement : Prop :=
  ∀ (Y : Scheme.{u}) [IsNoetherian Y] [IsReduced Y] (Z : Scheme.{u}) (ξ : Z ⟶ Y),
    (IsCurveNormalization ξ ↔ IsFinite ξ ∧ IsNormal Z ∧ IsBirational ξ) ∧
    (IsCurveNormalization ξ →
      (∀ (T : Scheme.{u}) [IsNormal T] (f : T ⟶ Y),
        (∀ η : genericPoints T, f η.1 ∈ genericPoints Y) →
          ∃! g : T ⟶ Z, g ≫ ξ = f) ∧
      (∀ (Z' : Scheme.{u}) (ξ' : Z' ⟶ Y), IsCurveNormalization ξ' →
        ∃! e : Z ≅ Z', e.hom ≫ ξ' = ξ))

end Langlands.AlgebraicGeometry
