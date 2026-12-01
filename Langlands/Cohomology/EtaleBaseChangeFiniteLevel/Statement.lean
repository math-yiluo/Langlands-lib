import Langlands.Geometry.EtaleGeometricCoefficientPullback
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.FieldTheory.IntermediateField.Algebraic

/-!
# Étale cohomology classes of a separable algebraic base change come from finite level

Let `L / K` be a separable algebraic field extension, `f : X ⟶ Spec K` a
quasi-compact quasi-separated morphism of schemes, and `A` a sheaf of `R`-modules on
the small étale site of `X`. Write `X_L = X ×_{Spec K} Spec L` and, for an
intermediate field `E`, `X_E = X ×_{Spec K} Spec E`, with the projections
`π : X_L ⟶ X`, `u_E : X_E ⟶ X` and the comparison map `p_E : X_L ⟶ X_E`.

The statement of this module says that every étale cohomology class of `X_L`
with coefficients `π^* A` is the pullback along `p_E`, followed by the canonical
isomorphism `p_E^* u_E^* A ≅ π^* A`, of a class of `X_E` with coefficients
`u_E^* A`, for some intermediate field `E` finite over `K`. This is the
surjectivity half of SGA 4, Exposé VII, Corollaire 5.8, for the projective
system of the schemes `X_E`, whose limit is `X_L`.
-/

noncomputable section

namespace Langlands.Cohomology.EtaleBaseChangeFiniteLevel

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Geometry Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtaleDerivedSections Langlands.Geometry.EtaleDerivedGlobalPullback

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe u wL wR

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))

/-- The base change `X_L = X ×_{Spec K} Spec L`. -/
abbrev geometricScheme : Scheme.{u} :=
  pullback f (Spec.algebraMap K L)

/-- The first projection `π : X_L ⟶ X`. -/
abbrev geometricProjection : geometricScheme (L := L) f ⟶ X :=
  pullback.fst f (Spec.algebraMap K L)

/-- The base change `X_E = X ×_{Spec K} Spec E` to an intermediate field `E`. -/
abbrev levelScheme (E : IntermediateField K L) : Scheme.{u} :=
  pullback f (Spec.algebraMap K E)

/-- The first projection `u_E : X_E ⟶ X`. -/
abbrev levelProjection (E : IntermediateField K L) : levelScheme f E ⟶ X :=
  pullback.fst f (Spec.algebraMap K E)

theorem specAlgebraMap_comp (E : IntermediateField K L) :
    Spec.algebraMap E L ≫ Spec.algebraMap K E = Spec.algebraMap K L := by
  rw [Spec.algebraMap, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
  congr 1

/-- The comparison map `p_E : X_L ⟶ X_E`: the identity on the factor `X`
and `Spec L ⟶ Spec E` on the second factor. -/
def levelMap (E : IntermediateField K L) : geometricScheme (L := L) f ⟶ levelScheme f E :=
  pullback.lift (pullback.fst f (Spec.algebraMap K L))
    (pullback.snd f (Spec.algebraMap K L) ≫ Spec.algebraMap E L)
    (by rw [Category.assoc, specAlgebraMap_comp, pullback.condition])

@[reassoc (attr := simp)]
theorem levelMap_levelProjection (E : IntermediateField K L) :
    levelMap f E ≫ levelProjection f E = geometricProjection (L := L) f :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem levelMap_snd (E : IntermediateField K L) :
    levelMap f E ≫ pullback.snd f (Spec.algebraMap K E) =
      pullback.snd f (Spec.algebraMap K L) ≫ Spec.algebraMap E L :=
  pullback.lift_snd _ _ _

variable (R : Type u) [CommRing R]

/-- The canonical isomorphism `p_E^* u_E^* A ≅ π^* A`, composed of the
inverse-image composition isomorphism and transport along
`p_E ≫ u_E = π`. -/
def levelCoefficientIso (E : IntermediateField K L) (A : ModuleSheaf X R) :
    (inverseImage (levelMap f E) R).obj ((inverseImage (levelProjection f E) R).obj A) ≅
      (inverseImage (geometricProjection (L := L) f) R).obj A :=
  (inverseImageComp R (levelProjection f E) (levelMap f E)).app A ≪≫
    (inverseImageCongr R (levelMap_levelProjection f E)).app A

/-- **Classes of a separable algebraic base change come from finite level.**
For a separable algebraic extension `L / K`, a quasi-compact
quasi-separated `f : X ⟶ Spec K` and a commutative ring `R`, every class of
`H^d(X_L, π^* A)` is the image, under pullback along `p_E : X_L ⟶ X_E`
followed by the canonical isomorphism `p_E^* u_E^* A ≅ π^* A`, of a class of
`H^d(X_E, u_E^* A)` for some intermediate field `E` finite over `K`. The
cohomology of `X_E` is taken with Mathlib's standard derived category of
sheaves on `X_E`; those of `X_L` and of `R`-modules are the given ones. -/
def BaseChangeCohomologyFiniteLevelStatement [Algebra.IsSeparable K L]
    [QuasiCompact f] [QuasiSeparated f]
    [HasDerivedCategory.{wL} (ModuleSheaf (geometricScheme (L := L) f) R)]
    [HasDerivedCategory.{wR} (ModuleCat.{u} R)] : Prop :=
  ∀ (A : ModuleSheaf X R) (d : ℕ)
    (c : (cohomology (geometricScheme (L := L) f) R d).obj
      ((inverseImage (geometricProjection (L := L) f) R).obj A)),
    ∃ (E : IntermediateField K L), FiniteDimensional K E ∧
      letI := HasDerivedCategory.standard (ModuleSheaf (levelScheme f E) R)
      ∃ cE : (cohomology (levelScheme f E) R d).obj
          ((inverseImage (levelProjection f E) R).obj A),
        (cohomologyPullbackWithCoefficients (levelMap f E) R d
          (levelCoefficientIso f R E A).hom).hom cE = c

end Langlands.Cohomology.EtaleBaseChangeFiniteLevel
