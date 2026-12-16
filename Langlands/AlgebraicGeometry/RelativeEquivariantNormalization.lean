import Langlands.AlgebraicGeometry.NormalizationModuli
import Langlands.AlgebraicGeometry.RadicialStratification
import Langlands.GroupScheme.SchemeAction

/-!
# Simultaneous normalizations for a finite étale group scheme

In Ngô §5.2 the Weyl group can be twisted on the curve. Its action and
all compatibility conditions are taken over the curve family.
-/

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme (SchemeAction)

universe u

namespace Langlands.AlgebraicGeometry

/-- An equivariant normalization of a family of covers of `X` with an action
of a group scheme on `X`. The lifted action preserves the parameter in `S`. -/
structure RelativeEquivariantNormalization {Y X A S : Scheme.{u}} {q : Y ⟶ X}
    {W : GroupScheme X} (x : X ⟶ A) (ρ : SchemeAction W (Over.mk q)) (a : S ⟶ A) where
  family : NormalizationFamily (q ≫ x) a
  action : SchemeAction W (Over.mk (family.toFamily ≫ q))
  invariant : ∀ (R : Over X) (w : R ⟶ W.X) (z : R ⟶ Over.mk (family.toFamily ≫ q)),
    (action.act w z).left ≫ family.proj = z.left ≫ family.proj
  equivariant : ∀ (R : Over X) (w : R ⟶ W.X) (z : R ⟶ Over.mk (family.toFamily ≫ q)),
    (action.act w z).left ≫ family.toFamily =
      (ρ.act w (z ≫ Over.homMk family.toFamily (by rfl))).left

namespace RelativeEquivariantNormalization

variable {Y X A S T : Scheme.{u}} {q : Y ⟶ X} {x : X ⟶ A} {W : GroupScheme X}
    {ρ : SchemeAction W (Over.mk q)} {a : S ⟶ A} {b : T ⟶ A}

/-- Cartesian arrows respecting the relative action on every test scheme. -/
def IsCartesian (M : RelativeEquivariantNormalization x ρ a)
    (N : RelativeEquivariantNormalization x ρ b) (t : S ⟶ T)
    (f : M.family.Z ⟶ N.family.Z) : Prop :=
  M.family.IsCartesian N.family t f ∧
    ∀ (R : Over X) (w : R ⟶ W.X) (z : R ⟶ Over.mk (M.family.toFamily ≫ q))
        (z' : R ⟶ Over.mk (N.family.toFamily ≫ q)), z.left ≫ f = z'.left →
      (M.action.act w z).left ≫ f = (N.action.act w z').left

/-- Every map to the parameter space pulls back the universal normalization,
and each object has a unique cartesian arrow to the universal one. -/
def IsUniversal (N : RelativeEquivariantNormalization x ρ b) : Prop :=
  (∀ (R : Scheme.{u}) (r : R ⟶ T),
    ∃ (M : RelativeEquivariantNormalization x ρ (r ≫ b)) (f : M.family.Z ⟶ N.family.Z),
      M.IsCartesian N r f) ∧
  (∀ (R : Scheme.{u}) (c : R ⟶ A) (M : RelativeEquivariantNormalization x ρ c),
    ∃! p : (R ⟶ T) × (M.family.Z ⟶ N.family.Z), M.IsCartesian N p.1 p.2)

end RelativeEquivariantNormalization

/-- The relative equivariant problem has a separated finite type fine moduli
scheme bijective over the parameter scheme on geometric points. -/
def RelativeEquivariantNormalizationStatement : Prop :=
  ∀ (Y X A : Scheme.{u}) (q : Y ⟶ X) (x : X ⟶ A) [AlgebraicGeometry.IsNoetherian A]
    (W : GroupScheme X) [IsFinite W.X.hom] [Etale W.X.hom] (ρ : SchemeAction W (Over.mk q)),
    IsGenericallyEtaleCurveCover q x →
    ∃ (B : Scheme.{u}) (p : B ⟶ A) (N : RelativeEquivariantNormalization x ρ p),
      IsSeparated p ∧ LocallyOfFiniteType p ∧ QuasiCompact p ∧ N.IsUniversal ∧
        BijectiveOnGeometricPoints p

end Langlands.AlgebraicGeometry
