import Langlands.AlgebraicGeometry.RelativeEquivariantNormalization

/-! # A comparison criterion for lifting relative group actions -/

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme (SchemeAction)

universe u

namespace Langlands.AlgebraicGeometry

/-- Given ordinary normalization moduli, the lifting condition is equality of two
classifying maps into another ordinary normalization space. Cartesian arrows
between families with lifts automatically respect the lifts. -/
def RelativeActionLiftStatement : Prop :=
  NormalizationModuliStatement.{u} →
  ∀ (Y X A : Scheme.{u}) (q : Y ⟶ X) (x : X ⟶ A) [AlgebraicGeometry.IsNoetherian A]
    (W : GroupScheme X) [IsFinite W.X.hom] [Etale W.X.hom] (ρ : SchemeAction W (Over.mk q)),
    IsGenericallyEtaleCurveCover q x →
    ∀ (B : Scheme.{u}) (p : B ⟶ A) (N : NormalizationFamily (q ≫ x) p), N.IsUniversal →
    ∃ (V : Scheme.{u}) (q' : V ⟶ X) (D : Scheme.{u}) (r : D ⟶ A)
      (C : NormalizationFamily (q' ≫ x) r) (c d : B ⟶ D),
      IsGenericallyEtaleCurveCover q' x ∧ C.IsUniversal ∧ IsSeparated r ∧
      LocallyOfFiniteType r ∧ QuasiCompact r ∧ c ≫ r = p ∧ d ≫ r = p ∧
      (∀ (S : Scheme.{u}) (a : S ⟶ A) (M : NormalizationFamily (q ≫ x) a)
        (t : S ⟶ B) (v : M.Z ⟶ N.Z), M.IsCartesian N t v →
          (t ≫ c = t ≫ d ↔ ∃ L : RelativeEquivariantNormalization x ρ a, L.family = M)) ∧
      (∀ (S T : Scheme.{u}) (a : S ⟶ A) (b : T ⟶ A)
        (L : RelativeEquivariantNormalization x ρ a) (L' : RelativeEquivariantNormalization x ρ b)
        (t : S ⟶ T) (v : L.family.Z ⟶ L'.family.Z),
        L.family.IsCartesian L'.family t v → L.IsCartesian L' t v)

end Langlands.AlgebraicGeometry
