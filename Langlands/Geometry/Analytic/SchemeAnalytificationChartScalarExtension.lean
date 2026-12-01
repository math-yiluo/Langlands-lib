import Langlands.Geometry.Analytic.AffineAnalytificationExtendedAtlasNaturality
import Langlands.Geometry.Analytic.SchemeAnalytificationAffineTests
import Langlands.Geometry.Analytic.SchemeAnalytificationChartCoordinatesBaseChange

/-! # Scalar extension on the affine charts of scheme analytification -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Analytic.SchemeAnalytification.Localized

open AffineAnalytification AffineSchemeAnalytification
open AffinoidAtlasPresentation.GroundFieldExtension (localizedFunctor)

variable (K L : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
  {X : Scheme} (f : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f]

local notation "fL" => baseChangedStructure (K := L) f
local notation "Uₗ" U => baseChangedChart (K := L) f U

/-- The scalar extension of the original affine analytification is the
 affine analytification of the actual preimage open. -/
def chartScalarExtensionIso (U : X.affineOpens) :
    (localizedFunctor K L).obj (localized K (chartPresentation K f U)) ≅
      localized L (chartPresentation L fL (Uₗ U)) :=
  localizedScalarExtensionBaseChangeIso K L (chartPresentation K f U) ≪≫
    localizedIsoOfAlgEquiv L (chartPresentation L fL (Uₗ U))
      (baseChangePresentation K L (chartPresentation K f U))
      (chartCoordinateBaseChange (L := L) f U).symm

variable {Y : Scheme} (f' : Y ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f']

private theorem chartScalarExtensionIso_of_coordinateSquare {U : X.affineOpens} {V : Y.affineOpens}
    (φ : CoordinateRing (structureMap f' V) →ₐ[K] CoordinateRing (structureMap f U))
    (ψ : CoordinateRing (structureMap (baseChangedStructure (K := L) f') (baseChangedChart f' V)) →ₐ[L]
      CoordinateRing (structureMap fL (Uₗ U)))
    (w : ψ.comp (chartCoordinateBaseChange (L := L) f' V).toAlgHom =
      (chartCoordinateBaseChange (L := L) f U).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id L L) φ)) :
    (localizedFunctor K L).map
        (localizedHom K (chartPresentation K f' V) (chartPresentation K f U) φ) ≫
      (chartScalarExtensionIso K L f' V).hom =
    (chartScalarExtensionIso K L f U).hom ≫ localizedHom L
      (chartPresentation L (baseChangedStructure (K := L) f') (baseChangedChart f' V))
      (chartPresentation L fL (Uₗ U)) ψ := by
  let P := chartPresentation K f' V
  let Q := chartPresentation K f U
  let PL := baseChangePresentation K L P
  let QL := baseChangePresentation K L Q
  let R := chartPresentation L (baseChangedStructure (K := L) f') (baseChangedChart f' V)
  let S := chartPresentation L fL (Uₗ U)
  let e := chartCoordinateBaseChange (L := L) f' V
  let d := chartCoordinateBaseChange (L := L) f U
  let φL := Algebra.TensorProduct.map (AlgHom.id L L) φ
  have hRing : φL.comp e.symm.toAlgHom = d.symm.toAlgHom.comp ψ := by
    apply AlgHom.ext
    intro a
    apply d.injective
    change d (φL (e.symm a)) = d (d.symm (ψ a))
    rw [AlgEquiv.apply_symm_apply]
    have wa := congrArg (fun m => m (e.symm a)) w
    change ψ (e (e.symm a)) = d (φL (e.symm a)) at wa
    rw [AlgEquiv.apply_symm_apply] at wa
    exact wa.symm
  have hAnalytic : localizedHom L PL QL φL ≫ localizedHom L R PL e.symm.toAlgHom =
      localizedHom L S QL d.symm.toAlgHom ≫ localizedHom L R S ψ := by
    have hp := (affineAnalytificationLocalizedFunctoriality L _ _ _ R R PL QL
      e.symm.toAlgHom φL).2.2.2.1
    have hq := (affineAnalytificationLocalizedFunctoriality L _ _ _ R R S QL
      ψ d.symm.toAlgHom).2.2.2.1
    rw [← hp, ← hq, hRing]
  change (localizedFunctor K L).map (localizedHom K P Q φ) ≫
      ((localizedScalarExtensionBaseChangeIso K L P).hom ≫ localizedHom L R PL e.symm.toAlgHom) =
    ((localizedScalarExtensionBaseChangeIso K L Q).hom ≫ localizedHom L S QL d.symm.toAlgHom) ≫
      localizedHom L R S ψ
  rw [← Category.assoc, localizedScalarExtensionBaseChangeIso_naturality, Category.assoc,
    hAnalytic, Category.assoc]

/-- The localized scalar-extension comparisons commute with the analytic
 maps given by an inclusion of affine opens. -/
theorem chartScalarExtensionIso_restriction {U V : X.affineOpens} (h : (U : X.Opens) ≤ V) :
    (localizedFunctor K L).map (affineRestriction K f h) ≫ (chartScalarExtensionIso K L f V).hom =
      (chartScalarExtensionIso K L f U).hom ≫
        affineRestriction L fL (U := Uₗ U) (V := Uₗ V)
          ((baseProjection (K := L) f).preimage_mono h) :=
  chartScalarExtensionIso_of_coordinateSquare K L f f _ _
    (chartCoordinateBaseChange_restriction (L := L) f h)

/-- The localized scalar-extension comparisons commute with maps of affine
 charts coming from morphisms of schemes. -/
theorem chartScalarExtensionIso_affineMap (g : X ⟶ Y) (hg : g ≫ f' = f)
    {U : X.affineOpens} {V : Y.affineOpens} (h : (U : X.Opens) ≤ g ⁻¹ᵁ (V : Y.Opens)) :
    (localizedFunctor K L).map (affineMap K f f' g hg h) ≫ (chartScalarExtensionIso K L f' V).hom =
      (chartScalarExtensionIso K L f U).hom ≫
        affineMap L fL (baseChangedStructure (K := L) f') (mapBaseChanged (L := L) g hg)
          (mapBaseChanged_over g hg) (U := Uₗ U) (V := baseChangedChart (K := L) f' V)
          (baseChangedChart_subordinate (L := L) g hg h) :=
  chartScalarExtensionIso_of_coordinateSquare K L f f' _ _
    (chartCoordinateBaseChange_openCoordinateMap (L := L) g hg h)

end Langlands.Analytic.SchemeAnalytification.Localized
