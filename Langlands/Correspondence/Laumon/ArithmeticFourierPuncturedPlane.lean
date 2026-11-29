import Langlands.Correspondence.Laumon.TameCovers
import Langlands.Correspondence.Laumon.TameFourier

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

private theorem affineLine_smul_comp (S : Scheme.{u}) (a b : Γ(S, ⊤)) :
    AffineSpace.smul PUnit.{u + 1} S a ≫ AffineSpace.smul PUnit.{u + 1} S b =
      AffineSpace.smul PUnit.{u + 1} S (a * b) := by
  apply AffineSpace.hom_ext
  · simp only [Category.assoc, AffineSpace.smul_over]
  · intro i
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.smul_appTop_coord, map_mul,
      AffineSpace.smul_appTop_coord, AffineSpace.smul_appTop_coord, map_mul,
      ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, AffineSpace.smul_over]
    ac_rfl

private theorem affineLine_smul_one (S : Scheme.{u}) :
    AffineSpace.smul PUnit.{u + 1} S 1 = 𝟙 _ := by
  apply AffineSpace.hom_ext
  · simp only [AffineSpace.smul_over, Category.id_comp]
  · intro i
    rw [AffineSpace.smul_appTop_coord, map_one, one_mul, Scheme.Hom.id_appTop, CommRingCat.id_apply]

private def affineLineScaleIso (S : Scheme.{u}) (a : Γ(S, ⊤)ˣ) :
    AffineSpace PUnit.{u + 1} S ≅ AffineSpace PUnit.{u + 1} S where
  hom := AffineSpace.smul PUnit.{u + 1} S (a : Γ(S, ⊤))
  inv := AffineSpace.smul PUnit.{u + 1} S (↑a⁻¹ : Γ(S, ⊤))
  hom_inv_id := by
    rw [affineLine_smul_comp, Units.mul_inv, affineLine_smul_one]
  inv_hom_id := by
    rw [affineLine_smul_comp, Units.inv_mul, affineLine_smul_one]

variable (k : Type u) [Field k]

local notation "Specₖ" => Spec (CommRingCat.of k)
local notation "A" => affineLine k
local notation "U" => Scheme.Opens.toScheme (Scheme.basicOpen (affineLine k) (lineCoordinate k))
local notation "p" => (A ↘ Specₖ)
local notation "j" => puncturedLineInclusion k

abbrev puncturedPlane : Scheme.{u} := AffineSpace PUnit.{u + 1} U

local notation "Q" => puncturedPlane k
local notation "s" => (Q ↘ U)

abbrev puncturedPlaneFirst : Q ⟶ A := AffineSpace.map PUnit.{u + 1} (j ≫ p)

local notation "v" => puncturedPlaneFirst k

def puncturedPlaneMap : Q ⟶ affinePlane k :=
  pullback.lift v (s ≫ j) (by
    change v ≫ p = (s ≫ j) ≫ p
    rw [puncturedPlaneFirst, AffineSpace.map_over, Category.assoc])

def puncturedScaleIso : Q ≅ Q :=
  affineLineScaleIso U
    (((A).isUnit_ι_appTop_basicOpen (lineCoordinate k)).unit)

theorem puncturedScaleIso_hom_over : (puncturedScaleIso k).hom ≫ s = s :=
  AffineSpace.smul_over _ _ _

theorem puncturedScaleIso_appTop_coord :
    (puncturedScaleIso k).hom.appTop (AffineSpace.coord U PUnit.unit) =
      (s).appTop (puncturedCoordinate k) * AffineSpace.coord U PUnit.unit :=
  (AffineSpace.smul_appTop_coord _ _ _ _).trans <|
    congrArg (fun t ↦ (s).appTop t * AffineSpace.coord U PUnit.unit)
      ((A).isUnit_ι_appTop_basicOpen (lineCoordinate k)).unit_spec

theorem puncturedPlaneMap_snd : puncturedPlaneMap k ≫ affinePlane.snd k = s ≫ j :=
  pullback.lift_snd _ _ _

theorem puncturedPlaneMap_fst : puncturedPlaneMap k ≫ affinePlane.fst k = v :=
  pullback.lift_fst _ _ _

theorem isPullback_puncturedPlaneMap :
    IsPullback (puncturedPlaneMap k) s (affinePlane.snd k) j := by
  have h : IsPullback (puncturedPlaneMap k ≫ affinePlane.fst k) s p (j ≫ p) := by
    rw [puncturedPlaneMap_fst]
    exact AffineSpace.isPullback_map _
  exact h.of_right (puncturedPlaneMap_snd k) ((IsPullback.of_hasPullback p p) :
    IsPullback (affinePlane.fst k) (affinePlane.snd k) p p)

theorem isPullback_puncturedScale :
    IsPullback ((puncturedScaleIso k).hom ≫ v) s p (j ≫ p) := by
  have h : IsPullback (puncturedScaleIso k).hom s s (𝟙 U) :=
    IsPullback.of_horiz_isIso ⟨by rw [puncturedScaleIso_hom_over, Category.comp_id]⟩
  have h' := h.paste_horiz (AffineSpace.isPullback_map (n := PUnit.{u + 1}) (j ≫ p))
  rw [Category.id_comp] at h'
  exact h'

theorem puncturedPlaneMap_appTop_stdPairing :
    (puncturedPlaneMap k).appTop (AffineSpace.stdPairing PUnit.{u + 1} Specₖ) =
      ((puncturedScaleIso k).hom ≫ v).appTop (lineCoordinate k) := by
  rw [AffineSpace.stdPairing, Finset.univ_unique, Finset.sum_singleton]
  change (puncturedPlaneMap k).appTop
    ((affinePlane.fst k).appTop (lineCoordinate k) * (affinePlane.snd k).appTop (lineCoordinate k)) = _
  rw [map_mul, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, puncturedPlaneMap_fst,
    ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, puncturedPlaneMap_snd,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  change (v).appTop (AffineSpace.coord Specₖ PUnit.unit) * (s).appTop (puncturedCoordinate k) =
    (puncturedScaleIso k).hom.appTop ((v).appTop (AffineSpace.coord Specₖ PUnit.unit))
  rw [AffineSpace.map_appTop_coord, puncturedScaleIso_appTop_coord, mul_comm]

def puncturedPlaneOver : Over Specₖ :=
  Over.mk (s ≫ (fourierPuncturedLine k).hom)

private instance puncturedPlaneOver_locallyOfFiniteType :
    LocallyOfFiniteType (puncturedPlaneOver k).hom := by
  have hs : LocallyOfFiniteType s :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := PUnit.{u + 1}) (j ≫ p))
      (inferInstance : LocallyOfFiniteType p)
  have hU : LocallyOfFiniteType (fourierPuncturedLine k).hom := inferInstance
  exact @locallyOfFiniteType_comp Q U Specₖ s (fourierPuncturedLine k).hom hs hU

private instance : QuasiCompact (puncturedPlaneOver k).hom :=
  inferInstanceAs (QuasiCompact (s ≫ (fourierPuncturedLine k).hom))

private instance : IsSeparated (puncturedPlaneOver k).hom :=
  inferInstanceAs (IsSeparated (s ≫ (fourierPuncturedLine k).hom))

def puncturedPlaneProjection : puncturedPlaneOver k ⟶ fourierPuncturedLine k :=
  Over.homMk s rfl

theorem puncturedPlaneMap_over :
    puncturedPlaneMap k ≫ (fourierPlane k).hom = (puncturedPlaneOver k).hom := by
  change puncturedPlaneMap k ≫ (affinePlane.fst k ≫ p) = s ≫ j ≫ p
  rw [← Category.assoc, puncturedPlaneMap_fst, puncturedPlaneFirst, AffineSpace.map_over]

def puncturedPlaneInclusion : puncturedPlaneOver k ⟶ fourierPlane k :=
  Over.homMk (puncturedPlaneMap k) (puncturedPlaneMap_over k)

theorem puncturedScaleFirst_over :
    ((puncturedScaleIso k).hom ≫ v) ≫ p = (puncturedPlaneOver k).hom := by
  change ((puncturedScaleIso k).hom ≫ v) ≫ p = s ≫ j ≫ p
  rw [Category.assoc, puncturedPlaneFirst, AffineSpace.map_over, ← Category.assoc,
    puncturedScaleIso_hom_over]

def puncturedScaleFirst : puncturedPlaneOver k ⟶ fourierLine k :=
  Over.homMk ((puncturedScaleIso k).hom ≫ v) (puncturedScaleFirst_over k)

def puncturedLineStructure : fourierPuncturedLine k ⟶ fourierBase k :=
  Over.homMk (fourierPuncturedLine k).hom (Category.comp_id _)

theorem isPullback_puncturedPlaneInclusion :
    IsPullback (puncturedPlaneInclusion k) (puncturedPlaneProjection k)
      (fourierSecondProjection k) (fourierPuncturedInclusion k) :=
  IsPullback.of_map (Over.forget Specₖ) (Over.OverMorphism.ext (puncturedPlaneMap_snd k))
    (isPullback_puncturedPlaneMap k)

theorem isPullback_puncturedScaleFirst :
    IsPullback (puncturedScaleFirst k) (puncturedPlaneProjection k)
      (fourierLineStructure k) (puncturedLineStructure k) :=
  IsPullback.of_map (Over.forget Specₖ) (Over.OverMorphism.ext (puncturedScaleFirst_over k))
    (isPullback_puncturedScale k)

private def liftBasicOpen {X Y : Scheme.{u}} (f : X ⟶ Y) (a : Γ(Y, ⊤))
    (ha : IsUnit (f.appTop a)) : X ⟶ (Y.basicOpen a).toScheme :=
  IsOpenImmersion.lift _ f (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change x ∈ f ⁻¹ᵁ (Y.basicOpen a)
    rw [Scheme.preimage_basicOpen_top, Scheme.basicOpen_of_isUnit _ ha]
    trivial)

private theorem liftBasicOpen_fac {X Y : Scheme.{u}} (f : X ⟶ Y) (a : Γ(Y, ⊤))
    (ha : IsUnit (f.appTop a)) : liftBasicOpen f a ha ≫ (Y.basicOpen a).ι = f :=
  IsOpenImmersion.lift_fac _ _ _

local notation "c" => AffineSpace.coord U PUnit.unit

/-- The open in the relative affine line where the first coordinate is a unit. -/
abbrev puncturedProduct : Scheme.{u} := ((Q).basicOpen c).toScheme

local notation "P" => puncturedProduct k

abbrev puncturedProductInclusion : P ⟶ Q := ((Q).basicOpen c).ι

local notation "i" => puncturedProductInclusion k

abbrev puncturedProductSnd : P ⟶ U := i ≫ s

local notation "t" => puncturedProductSnd k

private theorem puncturedProductCoord_isUnit : IsUnit ((i).appTop c) :=
  (Q).isUnit_ι_appTop_basicOpen c

private theorem puncturedProductFirstCoord :
    (i ≫ v).appTop (lineCoordinate k) = (i).appTop c := by
  change (i ≫ v).appTop (AffineSpace.coord Specₖ PUnit.unit) = (i).appTop c
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord]

def puncturedProductFst : P ⟶ U :=
  liftBasicOpen (i ≫ v) (lineCoordinate k) <|
    (puncturedProductFirstCoord k).symm ▸ puncturedProductCoord_isUnit k

theorem puncturedProductFst_comp : puncturedProductFst k ≫ j = i ≫ v :=
  liftBasicOpen_fac _ _ _

theorem puncturedProductFst_appTop :
    (puncturedProductFst k).appTop (puncturedCoordinate k) = (i).appTop c := by
  change (puncturedProductFst k).appTop ((j).appTop (lineCoordinate k)) = _
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, puncturedProductFst_comp,
    puncturedProductFirstCoord]

private theorem puncturedProductScaledCoord :
    (i ≫ (puncturedScaleIso k).hom ≫ v).appTop (lineCoordinate k) =
      (t).appTop (puncturedCoordinate k) * (i).appTop c := by
  change (i ≫ (puncturedScaleIso k).hom ≫ v).appTop (AffineSpace.coord Specₖ PUnit.unit) =
    (t).appTop ((j).appTop (lineCoordinate k)) * (i).appTop c
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply, AffineSpace.map_appTop_coord, puncturedScaleIso_appTop_coord]
  change (i).appTop ((s).appTop ((j).appTop (lineCoordinate k)) * c) = _
  rw [map_mul, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]

/-- Multiplication of the two punctured coordinates. -/
def puncturedProductMul : P ⟶ U :=
  liftBasicOpen (i ≫ (puncturedScaleIso k).hom ≫ v) (lineCoordinate k) <| by
    rw [puncturedProductScaledCoord]
    exact ((gmCoordinate_isUnit k).map (t).appTop.hom).mul
      (puncturedProductCoord_isUnit k)

theorem puncturedProductMul_comp :
    puncturedProductMul k ≫ j = i ≫ (puncturedScaleIso k).hom ≫ v :=
  liftBasicOpen_fac _ _ _

theorem puncturedProductMul_appTop :
    (puncturedProductMul k).appTop (puncturedCoordinate k) =
      (puncturedProductFst k).appTop (puncturedCoordinate k) *
        (t).appTop (puncturedCoordinate k) := by
  change (puncturedProductMul k).appTop ((j).appTop (lineCoordinate k)) = _
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, puncturedProductMul_comp,
    puncturedProductScaledCoord, puncturedProductFst_appTop, mul_comm]

private theorem isPullback_puncturedProductFst_aux :
    IsPullback (puncturedProductFst k) i j v := by
  apply IsOpenImmersion.isPullback _ _ _ _ (puncturedProductFst_comp k).symm
  change (v) ⁻¹ᵁ (((A).basicOpen (lineCoordinate k)).ι).opensRange =
    (((Q).basicOpen c).ι).opensRange
  simp only [Scheme.Opens.opensRange_ι, Scheme.preimage_basicOpen_top]
  change (Q).basicOpen ((v).appTop (AffineSpace.coord Specₖ PUnit.unit)) = _
  rw [AffineSpace.map_appTop_coord]

private theorem isPullback_puncturedProductMul_aux :
    IsPullback (puncturedProductMul k) i j ((puncturedScaleIso k).hom ≫ v) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (puncturedProductMul_comp k).symm
  change ((puncturedScaleIso k).hom ≫ v) ⁻¹ᵁ (((A).basicOpen (lineCoordinate k)).ι).opensRange =
    (((Q).basicOpen c).ι).opensRange
  simp only [Scheme.Opens.opensRange_ι, Scheme.preimage_basicOpen_top]
  change (Q).basicOpen (((puncturedScaleIso k).hom ≫ v).appTop
    (AffineSpace.coord Specₖ PUnit.unit)) = _
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord,
    puncturedScaleIso_appTop_coord]
  change (Q).basicOpen ((s).appTop ((j).appTop (lineCoordinate k)) * c) = _
  have h : IsUnit ((s).appTop ((j).appTop (lineCoordinate k))) :=
    ((A).isUnit_ι_appTop_basicOpen (lineCoordinate k)).map (s).appTop.hom
  rw [Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ h, top_inf_eq]

def puncturedProductOver : Over Specₖ :=
  Over.mk (i ≫ (puncturedPlaneOver k).hom)

instance : LocallyOfFiniteType (puncturedProductOver k).hom :=
  @locallyOfFiniteType_comp P Q Specₖ i (puncturedPlaneOver k).hom
    (inferInstanceAs (LocallyOfFiniteType ((Q).basicOpen c).ι))
    (puncturedPlaneOver_locallyOfFiniteType k)

instance : QuasiCompact (puncturedProductOver k).hom :=
  inferInstanceAs (QuasiCompact (i ≫ (puncturedPlaneOver k).hom))

instance : IsSeparated (puncturedProductOver k).hom :=
  inferInstanceAs (IsSeparated (i ≫ (puncturedPlaneOver k).hom))

def puncturedProductOpen : puncturedProductOver k ⟶ puncturedPlaneOver k :=
  Over.homMk i rfl

instance : IsOpenImmersion (puncturedProductOpen k).left :=
  inferInstanceAs (IsOpenImmersion i)

instance : QuasiCompact (puncturedProductOpen k).left :=
  inferInstanceAs (QuasiCompact i)

def puncturedProductFirst : puncturedProductOver k ⟶ fourierPuncturedLine k :=
  Over.homMk (puncturedProductFst k) (by
    change puncturedProductFst k ≫ j ≫ p = i ≫ s ≫ j ≫ p
    rw [← Category.assoc, puncturedProductFst_comp, Category.assoc, puncturedPlaneFirst,
      AffineSpace.map_over])

def puncturedProductSecond : puncturedProductOver k ⟶ fourierPuncturedLine k :=
  puncturedProductOpen k ≫ puncturedPlaneProjection k

def puncturedProductMultiplication : puncturedProductOver k ⟶ fourierPuncturedLine k :=
  Over.homMk (puncturedProductMul k) (by
    change puncturedProductMul k ≫ j ≫ p = i ≫ (puncturedPlaneOver k).hom
    rw [← Category.assoc, puncturedProductMul_comp, Category.assoc, puncturedScaleFirst_over])

theorem isPullback_puncturedProductMul :
    IsPullback (puncturedProductMultiplication k) (puncturedProductSecond k)
      (puncturedLineStructure k) (puncturedLineStructure k) := by
  have h := (isPullback_puncturedProductMul_aux k).paste_vert (isPullback_puncturedScale k)
  exact IsPullback.of_map (Over.forget Specₖ)
    (Over.OverMorphism.ext h.w) h

theorem isPullback_puncturedProductFst :
    IsPullback (puncturedProductFirst k) (puncturedProductOpen k)
      (fourierPuncturedInclusion k)
      (puncturedPlaneInclusion k ≫ fourierFirstProjection k) := by
  have h : ((puncturedPlaneInclusion k ≫ fourierFirstProjection k).left) = v :=
    puncturedPlaneMap_fst k
  apply IsPullback.of_map (Over.forget Specₖ)
  · apply Over.OverMorphism.ext
    change puncturedProductFst k ≫ j = i ≫ (puncturedPlaneInclusion k ≫ fourierFirstProjection k).left
    exact (puncturedProductFst_comp k).trans (congrArg (fun f ↦ i ≫ f) h.symm)
  · change IsPullback (puncturedProductFst k) i j
      (puncturedPlaneInclusion k ≫ fourierFirstProjection k).left
    rw [h]
    exact isPullback_puncturedProductFst_aux k

/-- The point of the punctured line with coordinate one over a given base map. -/
def puncturedLineOne {X : Scheme.{u}} (g : X ⟶ Specₖ) : X ⟶ U :=
  liftBasicOpen (AffineSpace.homOfVector g (fun _ : PUnit.{u + 1} ↦ 1))
    (lineCoordinate k) (by
      change IsUnit ((AffineSpace.homOfVector g (fun _ : PUnit.{u + 1} ↦ 1)).appTop
        (AffineSpace.coord Specₖ PUnit.unit))
      rw [AffineSpace.homOfVector_appTop_coord]
      exact isUnit_one)

theorem puncturedLineOne_over {X : Scheme.{u}} (g : X ⟶ Specₖ) :
    puncturedLineOne k g ≫ (fourierPuncturedLine k).hom = g := by
  change puncturedLineOne k g ≫ ((A).basicOpen (lineCoordinate k)).ι ≫ p = g
  rw [← Category.assoc, puncturedLineOne, liftBasicOpen_fac, AffineSpace.homOfVector_over]

/-- The point of the product with coordinates `(1, 1)` over a given base map. -/
def puncturedProductOne {X : Scheme.{u}} (g : X ⟶ Specₖ) : X ⟶ P :=
  liftBasicOpen (AffineSpace.homOfVector (puncturedLineOne k g) (fun _ ↦ 1)) c (by
    rw [AffineSpace.homOfVector_appTop_coord]
    exact isUnit_one)

theorem puncturedProductOne_over {X : Scheme.{u}} (g : X ⟶ Specₖ) :
    puncturedProductOne k g ≫ (puncturedProductOver k).hom = g := by
  change puncturedProductOne k g ≫ ((Q).basicOpen c).ι ≫ s ≫ j ≫ p = g
  rw [← Category.assoc, puncturedProductOne, liftBasicOpen_fac, ← Category.assoc,
    AffineSpace.homOfVector_over]
  exact puncturedLineOne_over k g

instance : IsIntegral (fourierPuncturedLine k).left := by
  have h : Nonempty U := (inferInstance : Nonempty Specₖ).map (puncturedLineOne k (𝟙 Specₖ))
  exact @isIntegral_of_isOpenImmersion U A ((A).basicOpen (lineCoordinate k)).ι
    inferInstance inferInstance h

instance : IsIntegral (puncturedProductOver k).left := by
  have h : Nonempty P := (inferInstance : Nonempty Specₖ).map (puncturedProductOne k (𝟙 Specₖ))
  have : IsIntegral U := inferInstanceAs (IsIntegral (fourierPuncturedLine k).left)
  exact @isIntegral_of_isOpenImmersion P Q ((Q).basicOpen c).ι inferInstance inferInstance h

end Langlands.Henniart.Laumon
