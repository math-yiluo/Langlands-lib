import Langlands.GroupScheme.AffineWeilRestriction
import Langlands.GroupScheme.Torus.Diagonalizable
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Equivariant points of a Weil restriction of a split torus -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.GroupScheme.FixedWeil

variable (R B X : Type u) [CommRing R] [CommRing B] [Algebra R B] [AddCommGroup X]

/-- All points of the restriction of scalars of the diagonalizable group of `X`. -/
abbrev unrestricted : CommAlgCat.{u} (CommRingCat.of R) ⥤ GrpCat.{u} :=
  AffineWeil.tensorFunctor R B ⋙ Diagonalizable.functor (CommRingCat.of B) X

variable {R B X} {W : Type v} [Group W]
  (ρ : W →* (B →ₐ[R] B)) (τ : W →* (X ≃ₗ[ℤ] X))

/-- The action on the first tensor factor, leaving the test algebra fixed. -/
def act (A : CommAlgCat.{u} (CommRingCat.of R)) (w : W) : B ⊗[R] A →ₐ[R] B ⊗[R] A :=
  Algebra.TensorProduct.map (ρ w) (AlgHom.id R A)

/-- A character-valued point is fixed under the diagonal action exactly when it is
an equivariant homomorphism from the character lattice to the units. -/
def points (A : CommAlgCat.{u} (CommRingCat.of R)) :
    Subgroup (Multiplicative X →* (B ⊗[R] A)ˣ) where
  carrier := {χ | ∀ (w : W) (x : X), χ (.ofAdd (τ w x)) =
    Units.map (act ρ A w).toMonoidHom (χ (.ofAdd x))}
  one_mem' := by intro w x; simp
  mul_mem' := by
    intro a b ha hb w x
    rw [MonoidHom.mul_apply, MonoidHom.mul_apply, map_mul, ha w x, hb w x]
  inv_mem' := by
    intro a ha w x
    rw [MonoidHom.inv_apply, MonoidHom.inv_apply, map_inv, ha w x]

variable {A C : CommAlgCat.{u} (CommRingCat.of R)}

/-- Acting on the cover commutes with extension of the test algebra. -/
theorem act_naturality (f : A ⟶ C) (w : W) (z : B ⊗[R] A) :
    ((AffineWeil.tensorFunctor R B).map f).hom (act ρ A w z) =
      act ρ C w (((AffineWeil.tensorFunctor R B).map f).hom z) := by
  let g : A →ₐ[R] C := f.hom
  change Algebra.TensorProduct.map (AlgHom.id R B) g (act ρ A w z) =
    act ρ C w (Algebra.TensorProduct.map (AlgHom.id R B) g z)
  unfold act
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply,
    ← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp]
  rfl

/-- Extension of coefficients restricted to equivariant points. -/
def map (f : A ⟶ C) : points ρ τ A →* points ρ τ C :=
  (((unrestricted R B X).map f).hom.comp (points ρ τ A).subtype).codRestrict
    (points ρ τ C) (by
      intro χ w x
      apply Units.ext
      change ((AffineWeil.tensorFunctor R B).map f).hom (χ.val (.ofAdd (τ w x)) : B ⊗[R] A) =
        act ρ C w (((AffineWeil.tensorFunctor R B).map f).hom (χ.val (.ofAdd x) : B ⊗[R] A))
      rw [χ.property w x]
      exact act_naturality ρ f w _)

/-- The fixed Weil restriction on affine tests. -/
def pointFunctor : CommAlgCat.{u} (CommRingCat.of R) ⥤ GrpCat.{u} where
  obj A := GrpCat.of (points ρ τ A)
  map f := GrpCat.ofHom (map ρ τ f)
  map_id A := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro χ
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((unrestricted R B X).map_id A) χ.val
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro χ
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((unrestricted R B X).map_comp f g) χ.val

/-- Forgetting equivariance on every test algebra. -/
def inclusion : pointFunctor ρ τ ⟶ unrestricted R B X where
  app A := GrpCat.ofHom (points ρ τ A).subtype
  naturality _ _ _ := rfl

/-- Smooth affine representability of the unrestricted and fixed functors, with the
latter embedded as a closed subgroup. -/
def RepresentationStatement : Prop :=
  ∀ {R B X : Type u} [CommRing R] [CommRing B] [Algebra R B] [AddCommGroup X]
    {W : Type v} [Group W] (ρ : W →* (B →ₐ[R] B)) (τ : W →* (X ≃ₗ[ℤ] X))
    [Module.Finite R B] [Module.Projective R B] [Module.Finite ℤ X] [Module.Free ℤ X]
    [Finite W], IsUnit (Nat.card W : R) →
    ∃ (U J : CommGroupScheme (Spec (CommRingCat.of R))) (i : J.toGrp ⟶ U.toGrp)
      (e : affinePointFunctor U.toGrp ≅ unrestricted R B X)
      (d : affinePointFunctor J.toGrp ≅ pointFunctor ρ τ),
      IsAffine U.toGrp.X.left ∧ Smooth U.toGrp.X.hom ∧
      IsAffine J.toGrp.X.left ∧ Smooth J.toGrp.X.hom ∧
      IsClosedImmersion i.hom.hom.left ∧
      ∀ (A : CommAlgCat.{u} (CommRingCat.of R)) (x : affinePoints J.toGrp A),
        e.hom.app A (affinePointsTarget J.toGrp i A x) =
          (inclusion ρ τ).app A (d.hom.app A x)

end Langlands.GroupScheme.FixedWeil
