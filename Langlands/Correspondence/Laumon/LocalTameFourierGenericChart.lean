import Langlands.Correspondence.Laumon.LocalTameFourier
import Langlands.Correspondence.Laumon.GmConstantSheaves
import Langlands.Correspondence.Laumon.TameCoverFibres

/-! # The blow-up chart over the arithmetic generic point -/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

local notation "S" => endTrait k FourierEnd.dualInfinity
local notation "η" => puncturedEnd k FourierEnd.dualInfinity
local notation "jη" => puncturedEndToTrait k FourierEnd.dualInfinity
local notation "A" => tameInfinityGenericChart k
local notation "p" => (A ↘ η)

/-- The uniformizer `t'` as a unit on the arithmetic generic point. -/
def tameInfinityGenericUniformizer : Γ(η, ⊤)ˣ :=
  Units.map (Scheme.ΓSpecIso (.of (endField k))).inv.hom.toMonoidHom
    (Units.mk0 _ (endUniformizer_coe_ne_zero k .dualInfinity))

private theorem genericUniformizer_val :
    ↑(tameInfinityGenericUniformizer k) = (jη).appTop
      ((Scheme.ΓSpecIso (.of (endRing k))).inv (endUniformizer k .dualInfinity)) := by
  have h := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (endRing k).subtype)
  exact congrArg (fun f ↦ f (endUniformizer k .dualInfinity)) h

private theorem blowUpGenericMap_over : tameInfinityBlowUpGenericMap k ≫ p = p :=
  AffineSpace.homOfVector_over _ _

private theorem blowUpGenericMap_appTop_coord (i : PUnit) :
    (tameInfinityBlowUpGenericMap k).appTop (AffineSpace.coord η i) =
      AffineSpace.coord η i * (p).appTop ↑(tameInfinityGenericUniformizer k) := by
  rw [genericUniformizer_val]
  exact AffineSpace.homOfVector_appTop_coord _ _ _

private def blowUpGenericInv : A ⟶ A :=
  AffineSpace.homOfVector p fun i ↦
    AffineSpace.coord η i * (p).appTop (↑(tameInfinityGenericUniformizer k)⁻¹)

private theorem blowUpGenericInv_over : blowUpGenericInv k ≫ p = p :=
  AffineSpace.homOfVector_over _ _

private theorem blowUpGenericInv_appTop_coord (i : PUnit) :
    (blowUpGenericInv k).appTop (AffineSpace.coord η i) =
      AffineSpace.coord η i * (p).appTop (↑(tameInfinityGenericUniformizer k)⁻¹) :=
  AffineSpace.homOfVector_appTop_coord _ _ _

/-- The blow-up chart map is an isomorphism over `η'`, with inverse `t = y/t'`. -/
def tameInfinityBlowUpGenericIso : A ≅ A where
  hom := tameInfinityBlowUpGenericMap k
  inv := blowUpGenericInv k
  hom_inv_id := by
    apply AffineSpace.hom_ext
    · rw [Category.assoc, blowUpGenericInv_over, blowUpGenericMap_over, Category.id_comp]
    · intro i
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, blowUpGenericInv_appTop_coord,
        map_mul, blowUpGenericMap_appTop_coord, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
        blowUpGenericMap_over, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one,
        Scheme.Hom.id_appTop, CommRingCat.id_apply]
  inv_hom_id := by
    apply AffineSpace.hom_ext
    · rw [Category.assoc, blowUpGenericMap_over, blowUpGenericInv_over, Category.id_comp]
    · intro i
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, blowUpGenericMap_appTop_coord,
        map_mul, blowUpGenericInv_appTop_coord, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
        blowUpGenericInv_over, mul_assoc, ← map_mul, Units.inv_mul, map_one, mul_one,
        Scheme.Hom.id_appTop, CommRingCat.id_apply]

/-- The inverse blow-up chart map leaves the projection to `η'` fixed. -/
theorem tameInfinityBlowUpGenericIso_inv_over : (tameInfinityBlowUpGenericIso k).inv ≫ p = p :=
  blowUpGenericInv_over k

/-- The inverse blow-up chart map sends the source coordinate to `y/t'`. -/
theorem tameInfinityBlowUpGenericIso_inv_appTop_coord :
    (tameInfinityBlowUpGenericIso k).inv.appTop (AffineSpace.coord η PUnit.unit) =
      AffineSpace.coord η PUnit.unit * (p).appTop (↑(tameInfinityGenericUniformizer k)⁻¹) :=
  blowUpGenericInv_appTop_coord k PUnit.unit

/-- The pullback of the multiplicative coordinate along the infinity end is `1/t'`. -/
theorem puncturedDualInfinityToGm_appTop_coordinate :
    (puncturedEndToGm k .dualInfinity).appTop (gmCoordinate k) =
      (↑(tameInfinityGenericUniformizer k)⁻¹ : Γ(η, ⊤)) := by
  rw [puncturedEndToGm_appTop_gmCoordinate]
  rw [endLineCoordinate, FourierEnd.coordinateExponent, zpow_neg_one]
  rfl

local notation "pS" => tameInfinityProjection k
local notation "V" => tameInfinityKernelOpen k

/-- The product `tt'` defining the kernel open on the source chart. -/
abbrev tameInfinityKernelCoordinate : Γ(tameInfinityChart k, ⊤) :=
  AffineSpace.coord S PUnit.unit *
    (pS).appTop ((Scheme.ΓSpecIso (.of (endRing k))).inv (endUniformizer k .dualInfinity))

/-- The unit `tt'` on the kernel open. -/
theorem isUnit_tameInfinityKernelCoordinate :
    IsUnit ((V).ι.appTop (tameInfinityKernelCoordinate k)) := by
  apply Scheme.isUnit_of_basicOpen_eq_top
  rw [← Scheme.preimage_basicOpen_top]
  exact (V).ι_preimage_self

/-- The structure map of the kernel open over `k`. -/
abbrev tameInfinityKernelBase : (V).toScheme ⟶ Spec (.of k) :=
  (V).ι ≫ pS ≫ Spec.map (CommRingCat.ofHom (endConstantHom k))

/-- The kernel's Kummer parameter, the source coordinate `t`. -/
def tameInfinityKernelToGm : (V).toScheme ⟶ gmOpen k :=
  gmUnitHom k (tameInfinityKernelBase k) ((V).ι.appTop (AffineSpace.coord S PUnit.unit)) <| by
    have h := isUnit_tameInfinityKernelCoordinate k
    rw [tameInfinityKernelCoordinate, map_mul] at h
    exact isUnit_of_mul_isUnit_left h

/-- The map from the generic `y`-chart to the source chart, given by `t = y/t'`. -/
abbrev tameInfinityGenericToSource : A ⟶ tameInfinityChart k :=
  (tameInfinityBlowUpGenericIso k).inv ≫ AffineSpace.map PUnit jη

/-- The projection from the generic `y`-chart to the `y`-line over `k`. -/
abbrev tameInfinityGenericToLine : A ⟶ affineLine k :=
  AffineSpace.map PUnit (puncturedEndToBase k .dualInfinity)

/-- The common inverse image of the two kernel opens, defined by `y ≠ 0`. -/
abbrev tameInfinityGenericOpen : (A).Opens := gmOpen (endField k)

local notation "U" => tameInfinityGenericOpen k
local notation "g" => tameInfinityGenericToSource k
local notation "q" => tameInfinityGenericToLine k

private theorem genericToSource_over : (g) ≫ pS = p ≫ jη := by
  rw [Category.assoc, AffineSpace.map_over, ← Category.assoc,
    tameInfinityBlowUpGenericIso_inv_over]

private theorem genericToSource_appTop_coord :
    (g).appTop (AffineSpace.coord S PUnit.unit) =
      AffineSpace.coord η PUnit.unit * (p).appTop (↑(tameInfinityGenericUniformizer k)⁻¹) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord,
    tameInfinityBlowUpGenericIso_inv_appTop_coord]

private theorem genericToSource_appTop_product :
    (g).appTop (tameInfinityKernelCoordinate k) = AffineSpace.coord η PUnit.unit := by
  rw [tameInfinityKernelCoordinate, map_mul, genericToSource_appTop_coord,
    ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, genericToSource_over,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← genericUniformizer_val,
    mul_assoc, ← map_mul, Units.inv_mul, map_one, mul_one]

private theorem genericToSource_preimage : (g) ⁻¹ᵁ V = U := by
  change (g) ⁻¹ᵁ (tameInfinityChart k).basicOpen (tameInfinityKernelCoordinate k) = _
  rw [Scheme.preimage_basicOpen_top, genericToSource_appTop_product]
  rfl

private theorem genericToLine_preimage : (q) ⁻¹ᵁ gmOpen k = U := by
  rw [gmOpen, Scheme.preimage_basicOpen_top]
  change (A).basicOpen ((q).appTop (AffineSpace.coord (Spec (.of k)) PUnit.unit)) = U
  rw [AffineSpace.map_appTop_coord]
  rfl

/-- The restricted comparison with the source kernel open. -/
def tameInfinityGenericOpenToKernel : (U).toScheme ⟶ (V).toScheme :=
  ((A).isoOfEq (genericToSource_preimage k).symm).hom ≫ (g ∣_ V)

/-- The restricted projection to the punctured `y`-line. -/
def tameInfinityGenericOpenToLine : (U).toScheme ⟶ gmOpen k :=
  ((A).isoOfEq (genericToLine_preimage k).symm).hom ≫ (q ∣_ gmOpen k)

local notation "gU" => tameInfinityGenericOpenToKernel k
local notation "qU" => tameInfinityGenericOpenToLine k

/-- The source kernel open pulls back to `y ≠ 0` under the inverse chart map. -/
theorem tameInfinityGenericOpenToKernel_isPullback : IsPullback gU (U).ι (V).ι g := by
  apply IsOpenImmersion.isPullback
  · simp only [tameInfinityGenericOpenToKernel, Category.assoc, morphismRestrict_ι,
      Scheme.isoOfEq_hom_ι_assoc]
  · simpa only [Scheme.Opens.opensRange_ι] using genericToSource_preimage k

/-- The punctured line pulls back to `y ≠ 0` under the projection to the `y`-line. -/
theorem tameInfinityGenericOpenToLine_isPullback :
    IsPullback qU (U).ι (gmOpen k).ι q := by
  apply IsOpenImmersion.isPullback
  · simp [tameInfinityGenericOpenToLine]
  · simpa only [Scheme.Opens.opensRange_ι] using genericToLine_preimage k

/-- The structure map of the common open over `k`. -/
abbrev tameInfinityGenericOpenBase : (U).toScheme ⟶ Spec (.of k) :=
  (U).ι ≫ p ≫ puncturedEndToBase k .dualInfinity

/-- The multiplicative parameter from the arithmetic generic point on the common open. -/
abbrev tameInfinityGenericOpenToEndGm : (U).toScheme ⟶ gmOpen k :=
  (U).ι ≫ p ≫ puncturedEndToGm k .dualInfinity

/-- The restriction to the source kernel open respects the structure maps over `k`. -/
theorem tameInfinityGenericOpenToKernel_over :
    (gU) ≫ tameInfinityKernelBase k = tameInfinityGenericOpenBase k := by
  rw [← Category.assoc, (tameInfinityGenericOpenToKernel_isPullback k).w,
    Category.assoc, ← Category.assoc g, genericToSource_over]
  simp only [Category.assoc, puncturedEndToTrait, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

/-- The map to the punctured `y`-line respects the structure maps over `k`. -/
theorem tameInfinityGenericOpenToLine_over :
    (qU) ≫ gmStructure k = tameInfinityGenericOpenBase k := by
  change (qU) ≫ ((gmOpen k).ι ≫ affineLine k ↘ Spec (.of k)) = _
  rw [← Category.assoc, (tameInfinityGenericOpenToLine_isPullback k).w,
    Category.assoc, tameInfinityGenericToLine, AffineSpace.map_over]

/-- The multiplicative parameter from `η'` respects the structure maps over `k`. -/
theorem tameInfinityGenericOpenToEndGm_over :
    tameInfinityGenericOpenToEndGm k ≫ gmStructure k = tameInfinityGenericOpenBase k := by
  simp only [tameInfinityGenericOpenToEndGm, tameInfinityGenericOpenBase, Category.assoc,
    puncturedEndToGm_comp_gmStructure]

/-- The source coordinate map respects the common structure map over `k`. -/
theorem tameInfinityGenericKernelToGm_over :
    ((gU) ≫ tameInfinityKernelToGm k) ≫ gmStructure k = tameInfinityGenericOpenBase k := by
  rw [Category.assoc, tameInfinityKernelToGm, gmUnitHom_comp_gmStructure,
    tameInfinityGenericOpenToKernel_over]

/-- The pullback of `tt'` to the common open is `y`. -/
theorem tameInfinityGenericOpenToKernel_appTop_product :
    (gU).appTop ((V).ι.appTop (tameInfinityKernelCoordinate k)) = gmCoordinate (endField k) := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    (tameInfinityGenericOpenToKernel_isPullback k).w, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply, genericToSource_appTop_product]
  rfl

/-- The pullback of the punctured line coordinate is `y`. -/
theorem tameInfinityGenericOpenToLine_appTop_coordinate :
    (qU).appTop (gmCoordinate k) = gmCoordinate (endField k) := by
  change (qU).appTop ((gmOpen k).ι.appTop
    (AffineSpace.coord (Spec (.of k)) PUnit.unit)) = _
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    (tameInfinityGenericOpenToLine_isPullback k).w, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    AffineSpace.map_appTop_coord]
  rfl

/-- On the common open the source Kummer parameter is the product of `y` and
the parameter `1/t'` from the arithmetic generic point. -/
theorem tameInfinityGenericOpenToKernel_appTop_coordinate :
    ((gU) ≫ tameInfinityKernelToGm k).appTop (gmCoordinate k) =
      (qU).appTop (gmCoordinate k) *
        (tameInfinityGenericOpenToEndGm k).appTop (gmCoordinate k) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, tameInfinityKernelToGm,
    gmUnitHom_appTop_gmCoordinate, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    (tameInfinityGenericOpenToKernel_isPullback k).w, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply, genericToSource_appTop_coord, map_mul,
    tameInfinityGenericOpenToLine_appTop_coordinate, tameInfinityGenericOpenToEndGm,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply, puncturedDualInfinityToGm_appTop_coordinate]
  rfl

end Langlands.Henniart.Laumon
