import Langlands.Geometry.Analytic.SchemeAnalytificationSpace
import Langlands.Geometry.EtaleGaloisAction
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.CategoryTheory.Comma.Over.Pullback

/-! # Algebraic base change of affine opens for scheme analytification -/

noncomputable section

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Analytic.SchemeAnalytification

open Langlands.Geometry.EtaleGaloisAction (baseChange)

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))

/-- Projection from the usual algebraic field base change to the original scheme. -/
abbrev baseProjection : baseChange k K f ⟶ X := pullback.fst f (Spec.algebraMap k K)

/-- The structure map on the actual scheme base change. -/
abbrev baseChangedStructure : baseChange k K f ⟶ Spec (CommRingCat.of K) :=
  pullback.snd f (Spec.algebraMap k K)

/-- The preimage of an affine open under the actual base-change projection. -/
abbrev baseChangedChart (U : X.affineOpens) : (baseChange k K f).affineOpens := by
  let : IsAffineHom (baseProjection (K := K) f) := MorphismProperty.pullback_fst _ _
    (show IsAffineHom (Spec.algebraMap k K) from inferInstance)
  exact ⟨baseProjection (K := K) f ⁻¹ᵁ (U : X.Opens), U.2.preimage (baseProjection (K := K) f)⟩

/-- The base-change projection restricted to an affine open and its preimage. -/
abbrev chartProjection (U : X.affineOpens) :
    (baseChangedChart (K := K) f U : Scheme.{u}) ⟶ (U : Scheme.{u}) :=
  morphismRestrict (baseProjection (K := K) f) (U : X.Opens)

/-- Restricted base change is the algebraic pullback of the affine open over the new field. -/
theorem isPullback_chartProjection (U : X.affineOpens) :
    IsPullback (chartProjection (K := K) f U)
      (structureMap (baseChangedStructure (K := K) f) (baseChangedChart f U))
      (structureMap f U) (Spec.algebraMap k K) :=
  (isPullback_morphismRestrict (baseProjection (K := K) f) (U : X.Opens)).paste_vert
    (IsPullback.of_hasPullback f (Spec.algebraMap k K))

/-- The pullback of an affine open with its given structure map is the
 actual affine open preimage in the pullback scheme. -/
def baseChangedChartIso (U : X.affineOpens) :
    pullback (structureMap f U) (Spec.algebraMap k K) ≅
      (baseChangedChart (K := K) f U : Scheme.{u}) :=
  (isPullback_chartProjection (K := K) f U).isoPullback.symm

@[reassoc (attr := simp)]
theorem baseChangedChartIso_hom_chartProjection (U : X.affineOpens) :
    (baseChangedChartIso (K := K) f U).hom ≫ chartProjection f U =
      pullback.fst (structureMap f U) (Spec.algebraMap k K) :=
  (isPullback_chartProjection f U).isoPullback_inv_fst

@[reassoc (attr := simp)]
theorem baseChangedChartIso_hom_structureMap (U : X.affineOpens) :
    (baseChangedChartIso (K := K) f U).hom ≫
        structureMap (baseChangedStructure (K := K) f) (baseChangedChart f U) =
      pullback.snd (structureMap f U) (Spec.algebraMap k K) :=
  (isPullback_chartProjection f U).isoPullback_inv_snd

/-- The affine open preimage inclusion is the actual base change of the
 original inclusion. -/
@[reassoc]
theorem baseChangedChartIso_hom_ι (U : X.affineOpens) :
    (baseChangedChartIso (K := K) f U).hom ≫ (baseChangedChart (K := K) f U).1.ι =
      (show pullback (structureMap f U) (Spec.algebraMap k K) ⟶ baseChange k K f from
        ((Over.pullback (Spec.algebraMap k K)).map
          (Over.homMk (U : X.Opens).ι rfl : Over.mk (structureMap f U) ⟶ Over.mk f)).left) := by
  let m := (Over.pullback (Spec.algebraMap k K)).map
    (Over.homMk (U : X.Opens).ι rfl : Over.mk (structureMap f U) ⟶ Over.mk f)
  let inc := (baseChangedChart (K := K) f U).1.ι
  let e := (baseChangedChartIso (K := K) f U).hom
  have hf : m.left ≫ baseProjection f =
      pullback.fst (structureMap f U) (Spec.algebraMap k K) ≫ (U : X.Opens).ι :=
    pullback.lift_fst _ _ _
  have hs : m.left ≫ baseChangedStructure f =
      pullback.snd (structureMap f U) (Spec.algebraMap k K) :=
    Over.w m
  apply pullback.hom_ext
  · change (e ≫ inc) ≫ baseProjection f = m.left ≫ baseProjection f
    have h := morphismRestrict_ι (baseProjection (K := K) f) (U : X.Opens)
    exact (Category.assoc _ _ _).trans ((congrArg (fun p => e ≫ p) h).symm.trans
      ((baseChangedChartIso_hom_chartProjection_assoc f U _).trans hf.symm))
  · change (e ≫ inc) ≫ baseChangedStructure f = m.left ≫ baseChangedStructure f
    exact (Category.assoc _ _ _).trans ((baseChangedChartIso_hom_structureMap f U).trans hs.symm)

/-- The pullback comparisons intertwine inclusions between the original affine opens. -/
theorem baseChangedChartIso_hom_naturality {U V : X.affineOpens} (h : U.1 ≤ V.1) :
    (show pullback (structureMap f U) (Spec.algebraMap k K) ⟶
        pullback (structureMap f V) (Spec.algebraMap k K) from
      ((Over.pullback (Spec.algebraMap k K)).map
        (Over.homMk (X.homOfLE h) ((reassoc_of% (Scheme.homOfLE_ι X h)) f) :
          Over.mk (structureMap f U) ⟶ Over.mk (structureMap f V))).left) ≫
      (baseChangedChartIso (K := K) f V).hom =
    (baseChangedChartIso (K := K) f U).hom ≫
      (baseChange k K f).homOfLE ((baseProjection (K := K) f).preimage_mono h) := by
  let B := Over.pullback (Spec.algebraMap k K)
  let i : Over.mk (structureMap f U) ⟶ Over.mk (structureMap f V) :=
    Over.homMk (X.homOfLE h) ((reassoc_of% (Scheme.homOfLE_ι X h)) f)
  let u : Over.mk (structureMap f U) ⟶ Over.mk f := Over.homMk U.1.ι rfl
  let v : Over.mk (structureMap f V) ⟶ Over.mk f := Over.homMk V.1.ι rfl
  have he : i ≫ v = u := Over.OverMorphism.ext (Scheme.homOfLE_ι X h)
  have hm : (B.map i).left ≫ (B.map v).left = (B.map u).left :=
    congrArg (fun m => m.left) ((B.map_comp i v).symm.trans (congrArg B.map he))
  let inc := (baseChangedChart (K := K) f V).1.ι
  let eU := (baseChangedChartIso (K := K) f U).hom
  let eV := (baseChangedChartIso (K := K) f V).hom
  let j := (baseChange k K f).homOfLE ((baseProjection (K := K) f).preimage_mono h)
  apply (cancel_mono inc).mp
  change ((B.map i).left ≫ eV) ≫ inc = (eU ≫ j) ≫ inc
  have hu : eU ≫ j ≫ inc = (B.map u).left :=
    (congrArg (fun m => eU ≫ m) (Scheme.homOfLE_ι (baseChange k K f) _)).trans
      (baseChangedChartIso_hom_ι f U)
  exact (Category.assoc _ _ _).trans ((congrArg (fun m => (B.map i).left ≫ m)
    (baseChangedChartIso_hom_ι f V)).trans (hm.trans (hu.symm.trans (Category.assoc _ _ _).symm)))

/-- The preimages of the original affine opens cover the actual base-changed scheme. -/
theorem baseChangedChart_covers (x : baseChange k K f) :
    ∃ U : X.affineOpens, x ∈ (baseChangedChart (K := K) f U).1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, _⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (baseProjection (K := K) f x)) isOpen_univ
  exact ⟨⟨U, hU⟩, hx⟩

end Langlands.Analytic.SchemeAnalytification
