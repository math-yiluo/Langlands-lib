import Langlands.Geometry.Building.KPZeroSubgroups
import Langlands.GroupScheme.IntegralModel.UnramifiedBuildingSemilinearAction
import Langlands.Geometry.Building.AffineWeylFacetFixing

/-! # Transport up to the whole-apartment zero fixer -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

open AffineRootSystem AffineRootSystem.GalleryGeometry

private instance extendedAffineHom {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] : IsAffineHom (baseChanged F (inertiaFixedField F) G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F (inertiaFixedField F)))
  infer_instance

/-- For two Galois-stable charts each admitting a stable chamber, transport
fixing their intersection has a representative in the zero subgroup whose
Galois discrepancies fix the entire source apartment and belong to the zero subgroup. -/
def PrasadUnramifiedTransporterStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (B : MaximalUnramified.BuildingData F (baseChanged F (inertiaFixedField F) G))
    (A : MaximalUnramified.SemilinearApartmentData B)
    (E : UnramifiedZeroDatum F (baseChanged F (inertiaFixedField F) G))
    (t : rationalPoints (baseChanged F (inertiaFixedField F) G))
    (x y : B.Apartment), IsRegular B.affineRoots x → IsRegular B.affineRoots y →
    (∀ σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F,
      ∃ (d : normalizerPoints B.i) (e : B.Apartment ≃ᵃ[ℝ] B.Apartment),
        (d : rationalPoints _) = t⁻¹ * rationalConjugate F (inertiaFixedField F) G σ t ∧
        e ∈ rootStabilizer B.affineRoots ∧ (∀ z, e z = A.apartment σ z) ∧
        facetRel B.affineRoots x (e x) ∧ facetRel B.affineRoots y (d • e y)) →
    let U := B.apartmentMap '' Set.univ
    (U ∩ t • U).Nonempty →
      ∃ r ∈ E.zeroPoints, t⁻¹ * r ∈ normalizerPoints B.i ∧
        r ∈ B.pointwiseFixer (U ∩ t • U) ∧
        ∀ σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F,
          r⁻¹ * rationalConjugate F (inertiaFixedField F) G σ r ∈
            E.zeroPoints ⊓ B.pointwiseFixer U

end Langlands.Geometry.Building
