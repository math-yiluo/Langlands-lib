import Langlands.AlgebraicGeometry.NormalizationModuli

/-!
# Equivariant simultaneous normalizations

The extra structure in the cameral moduli problem in Ngô §5.2 is an action
on the normalizing curve compatible with the action on the target.
-/

open CategoryTheory AlgebraicGeometry

universe u v

namespace Langlands.AlgebraicGeometry

/-- A simultaneous normalization with an action over the test scheme,
equivariant for the specified action on the family being normalized. -/
structure EquivariantNormalizationFamily {Y A S : Scheme.{u}} {y : Y ⟶ A}
    {W : Type v} [Group W] (ρ : W →* Aut (Over.mk y)) (a : S ⟶ A) where
  family : NormalizationFamily y a
  action : W →* Aut (Over.mk family.proj)
  equivariant : ∀ w : W,
    (action w).asIso.hom.left ≫ family.toFamily = family.toFamily ≫ (ρ w).asIso.hom.left

namespace EquivariantNormalizationFamily

variable {Y A S T : Scheme.{u}} {y : Y ⟶ A} {a : S ⟶ A} {b : T ⟶ A}
    {W : Type v} [Group W] {ρ : W →* Aut (Over.mk y)}

/-- An equivariant change of base of simultaneous normalizations. -/
def IsCartesian (M : EquivariantNormalizationFamily ρ a) (N : EquivariantNormalizationFamily ρ b)
    (t : S ⟶ T) (f : M.family.Z ⟶ N.family.Z) : Prop :=
  M.family.IsCartesian N.family t f ∧
    ∀ w : W, (M.action w).asIso.hom.left ≫ f = f ≫ (N.action w).asIso.hom.left

/-- The cartesian universal property over all test schemes for the equivariant problem. -/
def IsUniversal (N : EquivariantNormalizationFamily ρ b) : Prop :=
  (∀ (R : Scheme.{u}) (r : R ⟶ T),
    ∃ (M : EquivariantNormalizationFamily ρ (r ≫ b)) (f : M.family.Z ⟶ N.family.Z),
      M.IsCartesian N r f) ∧
  (∀ (R : Scheme.{u}) (c : R ⟶ A) (M : EquivariantNormalizationFamily ρ c),
    ∃! p : (R ⟶ T) × (M.family.Z ⟶ N.family.Z), M.IsCartesian N p.1 p.2)

end EquivariantNormalizationFamily

/-- Equivariance cuts out a closed subscheme of a separated fine moduli
scheme of simultaneous normalizations. The universal curve is pulled back. -/
def EquivariantNormalizationStatement : Prop :=
  ∀ (Y A B : Scheme.{u}) (y : Y ⟶ A) (p : B ⟶ A) [IsSeparated p]
    (U : NormalizationFamily y p) (W : Type v) [Group W] [Finite W]
    (ρ : W →* Aut (Over.mk y)), U.IsUniversal →
    ∃ (E : Scheme.{u}) (i : E ⟶ B) (N : EquivariantNormalizationFamily ρ (i ≫ p)),
      IsClosedImmersion i ∧ N.IsUniversal ∧
      ∃ f : N.family.Z ⟶ U.Z, N.family.IsCartesian U i f

end Langlands.AlgebraicGeometry
