import Langlands.Cohomology.EtaleBaseChangeFiniteLevel.Statement

/-!
# Global sections of a separable algebraic base change come from finite level

In the setting of `Langlands.Cohomology.EtaleBaseChangeFiniteLevel.Statement`
(a separable algebraic extension `L / K`, a quasi-compact quasi-separated
`f : X ⟶ Spec K`, the base changes `X_L` and `X_E` with the projections
`π : X_L ⟶ X`, `u_E : X_E ⟶ X` and the comparison maps `p_E : X_L ⟶ X_E`),
the statement of this module says: if `φ : B ⟶ C` is a morphism of sheaves of
`R`-modules on the small étale site of `X` and `s` is a global section of
`π^* B` killed by `π^* φ`, then for some intermediate field `E` finite over
`K` there is a global section of `u_E^* B` killed by `u_E^* φ` whose pullback
along `p_E`, followed by `p_E^* u_E^* B ≅ π^* B`, is `s`.

This is the degree-zero case of SGA 4, Exposé VII, Corollaire 5.8 (global
sections of `X_L` are the filtered colimit of those of the `X_E`), combined
with the exactness of filtered colimits of modules.
-/

noncomputable section

namespace Langlands.Cohomology.EtaleBaseChangeFiniteLevel

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Geometry Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtaleDerivedSections Langlands.Geometry.EtaleDerivedGlobalPullback

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K)) (R : Type u) [CommRing R]

/-- **Global sections killed by a sheaf map come from finite level.**
For a separable algebraic extension `L / K` and a quasi-compact
quasi-separated `f : X ⟶ Spec K`, let `φ : B ⟶ C` be a morphism of sheaves of
`R`-modules on the small étale site of `X` and `s` a global section of
`π^* B` on `X_L` with `(π^* φ)(s) = 0`. Then there are an intermediate field
`E` finite over `K` and a global section `s_E` of `u_E^* B` on `X_E` with
`(u_E^* φ)(s_E) = 0` whose pullback along `p_E`, followed by the canonical
isomorphism `p_E^* u_E^* B ≅ π^* B`, is `s`. -/
def BaseChangeSectionsFiniteLevelStatement [Algebra.IsSeparable K L]
    [QuasiCompact f] [QuasiSeparated f] : Prop :=
  ∀ {B C : ModuleSheaf X R} (φ : B ⟶ C)
    (s : (sections (geometricScheme (L := L) f) R).obj
      ((inverseImage (geometricProjection (L := L) f) R).obj B)),
    ((sections (geometricScheme (L := L) f) R).map
      ((inverseImage (geometricProjection (L := L) f) R).map φ)).hom s = 0 →
    ∃ (E : IntermediateField K L), FiniteDimensional K E ∧
      ∃ sE : (sections (levelScheme f E) R).obj
          ((inverseImage (levelProjection f E) R).obj B),
        (sectionsPullbackWithCoefficients (levelMap f E) R
          (levelCoefficientIso f R E B).hom).hom sE = s ∧
        ((sections (levelScheme f E) R).map
          ((inverseImage (levelProjection f E) R).map φ)).hom sE = 0

end Langlands.Cohomology.EtaleBaseChangeFiniteLevel
