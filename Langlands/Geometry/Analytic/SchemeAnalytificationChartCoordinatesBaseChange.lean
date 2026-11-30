import Langlands.Geometry.Analytic.SchemeAnalytificationAffineOpenBaseChange
import Langlands.Geometry.Analytic.SchemeAnalytificationMorphism
import Langlands.Geometry.Analytic.SchemeAnalytificationRationalPoints
import Langlands.AlgebraicGeometry.PointTopology.AffineBaseChangeGeneration

/-! # Scalar extension of the actual coordinate rings of affine opens -/

noncomputable section

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Analytic.SchemeAnalytification

open AffineSchemeAnalytification
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Geometry.EtaleGaloisAction (baseChange)

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))

private def baseChangedChartOverIso (U : X.affineOpens) :
    ringBaseChange K L (Over.mk (structureMap f U)) ≅
      Over.mk (structureMap (baseChangedStructure (K := L) f) (baseChangedChart f U)) :=
  Over.isoMk (baseChangedChartIso (K := L) f U)
    (baseChangedChartIso_hom_structureMap f U)

/-- The coordinate ring of the affine preimage is the original coordinate ring
 tensored with the new field. -/
def chartCoordinateBaseChange (U : X.affineOpens) :
    (L ⊗[K] CoordinateRing (structureMap f U)) ≃ₐ[L]
      CoordinateRing (structureMap (baseChangedStructure (K := L) f) (baseChangedChart f U)) := by
  let V := baseChangedChart (K := L) f U
  letI : IsAffine (U : Scheme.{u}) := U.2
  letI : IsAffine (V : Scheme.{u}) := V.2
  letI : IsAffine (ringBaseChange K L (Over.mk (structureMap f U))).left :=
    IsAffine.of_isIso (baseChangedChartIso (K := L) f U).hom
  exact (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L)
    (coordinateAlgEquiv (structureMap f U))).trans
      ((ringBaseChangeCoordinateAlgEquiv K L (Over.mk (structureMap f U))).trans
        ((affineCoordinateAlgEquiv L (baseChangedChartOverIso f U).symm).trans
          (coordinateAlgEquiv (structureMap (baseChangedStructure f) V)).symm))

/-- The original coordinate ring maps by actual pullback of sections along the
 affine projection. -/
theorem chartCoordinateBaseChange_one_tmul (U : X.affineOpens)
    (a : CoordinateRing (structureMap f U)) :
    chartCoordinateBaseChange (L := L) f U (1 ⊗ₜ[K] a) =
      (chartProjection (K := L) f U).appTop a := by
  change (baseChangedChartIso (K := L) f U).inv.appTop
    (ringBaseChangeCoordinateAlgEquiv K L (Over.mk (structureMap f U))
      (1 ⊗ₜ[K] (coordinateAlgEquiv (structureMap f U) a))) = _
  rw [ringBaseChangeCoordinateAlgEquiv_one_tmul]
  change (((baseChangedChartIso (K := L) f U).inv ≫
    pullback.fst (structureMap f U) (Spec.algebraMap K L)).appTop) a = _
  rw [(Iso.inv_comp_eq (baseChangedChartIso (K := L) f U)).mpr
    (baseChangedChartIso_hom_chartProjection f U).symm]

variable {Y : Scheme.{u}} (f' : Y ⟶ Spec (CommRingCat.of K))

private theorem chartCoordinateBaseChange_square {U : X.affineOpens} {V : Y.affineOpens}
    (φ : CoordinateRing (structureMap f' V) →ₐ[K] CoordinateRing (structureMap f U))
    (ψ : CoordinateRing (structureMap (baseChangedStructure (K := L) f') (baseChangedChart f' V)) →ₐ[L]
      CoordinateRing (structureMap (baseChangedStructure (K := L) f) (baseChangedChart f U)))
    (h : ∀ a : CoordinateRing (structureMap f' V),
      ψ ((chartProjection (K := L) f' V).appTop a) =
        (chartProjection (K := L) f U).appTop (φ a)) :
    ψ.comp (chartCoordinateBaseChange (L := L) f' V).toAlgHom =
      (chartCoordinateBaseChange (L := L) f U).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id L L) φ) := by
  let A := CoordinateRing (structureMap (baseChangedStructure (K := L) f) (baseChangedChart f U))
  let : Algebra K A := Algebra.compHom A (algebraMap K L)
  let : IsScalarTower K L A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  apply Algebra.TensorProduct.ext
  · exact Subsingleton.elim _ _
  · apply AlgHom.ext
    intro a
    change ψ (chartCoordinateBaseChange (L := L) f' V (1 ⊗ₜ[K] a)) =
      chartCoordinateBaseChange (L := L) f U
        (Algebra.TensorProduct.map (AlgHom.id L L) φ (1 ⊗ₜ[K] a))
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, chartCoordinateBaseChange_one_tmul,
      chartCoordinateBaseChange_one_tmul, h]

/-- Restricting sections along an inclusion of the affine preimages extends
 the original restriction map by scalars. -/
theorem chartCoordinateBaseChange_restriction {U V : X.affineOpens}
    (h : (U : X.Opens) ≤ V) :
    (restriction (baseChangedStructure (K := L) f)
      (U := baseChangedChart f V) (V := baseChangedChart f U)
      ((baseProjection (K := L) f).preimage_mono h)).comp
        (chartCoordinateBaseChange (L := L) f V).toAlgHom =
      (chartCoordinateBaseChange (L := L) f U).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id L L) (restriction f h)) := by
  apply chartCoordinateBaseChange_square f f
  intro a
  simp only [restriction, coordinateMap_apply]
  have w := morphismRestrict_homOfLE (baseProjection (K := L) f) (U : X.Opens) (V : X.Opens) h
  simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using
    congrArg (fun m => m.appTop a) w.symm

variable {f f'} (g : X ⟶ Y) (hg : g ≫ f' = f)

/-- The arrow of actual scheme pullbacks induced by a morphism over the original field. -/
abbrev mapBaseChanged : baseChange K L f ⟶ baseChange K L f' :=
  ((Over.pullback (Spec.algebraMap K L)).map
    (Over.homMk g hg : Over.mk f ⟶ Over.mk f')).left

@[reassoc (attr := simp)]
theorem mapBaseChanged_projection :
    mapBaseChanged (L := L) g hg ≫ baseProjection f' = baseProjection f ≫ g :=
  pullback.lift_fst _ _ _

theorem mapBaseChanged_over :
    mapBaseChanged (L := L) g hg ≫ baseChangedStructure f' = baseChangedStructure f :=
  Over.w ((Over.pullback (Spec.algebraMap K L)).map (Over.homMk g hg : Over.mk f ⟶ Over.mk f'))

/-- Base change takes a map subordinate to two affine opens to a map
 subordinate to their actual preimages. -/
theorem baseChangedChart_subordinate {U : X.affineOpens} {V : Y.affineOpens}
    (h : (U : X.Opens) ≤ g ⁻¹ᵁ (V : Y.Opens)) :
    (baseChangedChart (K := L) f U).1 ≤
      (mapBaseChanged (L := L) g hg) ⁻¹ᵁ (baseChangedChart (K := L) f' V).1 := by
  change baseProjection (K := L) f ⁻¹ᵁ (U : X.Opens) ≤
    (mapBaseChanged (L := L) g hg) ⁻¹ᵁ (baseProjection (K := L) f' ⁻¹ᵁ (V : Y.Opens))
  rw [← Scheme.Hom.comp_preimage, mapBaseChanged_projection, Scheme.Hom.comp_preimage]
  exact (baseProjection (K := L) f).preimage_mono h

/-- Naturality of the coordinate equivalences for a map between two affine
 restrictions of a scheme morphism. -/
theorem chartCoordinateBaseChange_openCoordinateMap {U : X.affineOpens} {V : Y.affineOpens}
    (h : (U : X.Opens) ≤ g ⁻¹ᵁ (V : Y.Opens)) :
    (openCoordinateMap (mapBaseChanged (L := L) g hg) (mapBaseChanged_over g hg)
      (U := baseChangedChart f U) (V := baseChangedChart f' V)
      (baseChangedChart_subordinate (L := L) g hg h)).comp
        (chartCoordinateBaseChange (L := L) f' V).toAlgHom =
      (chartCoordinateBaseChange (L := L) f U).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id L L) (openCoordinateMap g hg h)) := by
  apply chartCoordinateBaseChange_square f f'
  intro a
  let gL := mapBaseChanged (L := L) g hg
  let gChart := g.resLE (V : Y.Opens) (U : X.Opens) h
  let gChartL := gL.resLE (baseChangedChart (K := L) f' V).1 (baseChangedChart (K := L) f U).1
    (baseChangedChart_subordinate (L := L) g hg h)
  have w : gChartL ≫ chartProjection (K := L) f' V =
      chartProjection (K := L) f U ≫ gChart := by
    apply (cancel_mono (V : Y.Opens).ι).mp
    simp only [Category.assoc, chartProjection, gChart, gChartL, morphismRestrict_ι,
      morphismRestrict_ι_assoc, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι_assoc, gL,
      mapBaseChanged_projection]
  simp only [openCoordinateMap_apply]
  simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using
    congrArg (fun m => m.appTop a) w

end Langlands.Analytic.SchemeAnalytification
