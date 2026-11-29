import Langlands.AlgebraicGeometry.CartierBoundaryResidueDimension
import Langlands.AlgebraicGeometry.PointTopology.IteratedAffineSpace
import Langlands.AlgebraicGeometry.StalkIntersectionAlgebra
import Langlands.CommutativeAlgebra.ValuationResidueTranscendence

/-! # Restricting a stalk valuation along a dominant morphism -/

universe u

open AlgebraicGeometry CategoryTheory IsLocalRing Algebra

noncomputable section

namespace Langlands.AlgebraicGeometry

open PointTopology Langlands.CommutativeAlgebra

set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsDominant f] (x : X)
  [ValuationRing (X.presheaf.stalk x)]

theorem dominant_map_genericPoint : f (genericPoint X) = genericPoint Y :=
  (isGenericPoint_univ_of_denseRange f.continuous f.denseRange (genericPoint_spec X)).eq
    (genericPoint_spec Y)

/-- The map on function fields of a dominant morphism. -/
abbrev dominantFunctionFieldMap : Y.functionField ⟶ X.functionField :=
  functionFieldMap f (dominant_map_genericPoint f)

omit [ValuationRing (X.presheaf.stalk x)] in
theorem dominantFunctionFieldMap_stalkSpecializes :
    Y.presheaf.stalkSpecializes (genericPoint_specializes (f x)) ≫ dominantFunctionFieldMap f =
      f.stalkMap x ≫ X.presheaf.stalkSpecializes (genericPoint_specializes x) := by
  rw [dominantFunctionFieldMap, functionFieldMap, ← Category.assoc]
  have h := f.stalkSpecializes_stalkMap (genericPoint X) x (genericPoint_specializes x)
  rw [← h]
  congr 1
  simp

/-- The source stalk as a valuation subring of its function field. -/
abbrev sourceStalkValuation : ValuationSubring X.functionField := stalkValuationSubring X x

/-- The valuation ring obtained by restricting the source stalk valuation to the
target function field. -/
def restrictedStalkValuation : ValuationSubring Y.functionField :=
  (sourceStalkValuation x).comap (dominantFunctionFieldMap f).hom

/-- The local ring of the image point maps to the restricted valuation ring. -/
def stalkToRestrictedValuation : Y.presheaf.stalk (f x) →+* restrictedStalkValuation f x :=
  (algebraMap (Y.presheaf.stalk (f x)) Y.functionField).codRestrict
    (restrictedStalkValuation f x).toSubring fun a ↦ by
      change (dominantFunctionFieldMap f).hom (algebraMap (Y.presheaf.stalk (f x)) Y.functionField a)
        ∈ stalkImageSubring X x
      refine ⟨f.stalkMap x a, ?_⟩
      exact (congrArg (fun g : Y.presheaf.stalk (f x) ⟶ X.functionField ↦ g a)
        (dominantFunctionFieldMap_stalkSpecializes f x)).symm

theorem valuationComapHom_stalkToRestrictedValuation :
    (valuationComapHom (sourceStalkValuation x) (dominantFunctionFieldMap f).hom).comp
      (stalkToRestrictedValuation f x) =
      ((stalkEquivImage X x).toRingHom.comp (f.stalkMap x).hom :
        Y.presheaf.stalk (f x) →+* sourceStalkValuation x) := by
  ext a
  exact congrArg (fun g : Y.presheaf.stalk (f x) ⟶ X.functionField ↦ g a)
    (dominantFunctionFieldMap_stalkSpecializes f x)

instance : IsLocalHom (stalkToRestrictedValuation f x) where
  map_nonunit a ha := by
    have hh := ha.map (valuationComapHom (sourceStalkValuation x) (dominantFunctionFieldMap f).hom)
    rw [← RingHom.comp_apply, valuationComapHom_stalkToRestrictedValuation] at hh
    let e : X.presheaf.stalk x ≃+* sourceStalkValuation x := stalkEquivImage X x
    have he : IsUnit (e (f.stalkMap x a)) := hh
    have he' := he.map e.symm.toRingHom
    change IsUnit (e.symm (e (f.stalkMap x a))) at he'
    rw [e.symm_apply_apply] at he'
    exact he'.of_map (f.stalkMap x).hom a

/-- The centre map of the restricted valuation on the original target. -/
def restrictedValuationCenter : Spec (CommRingCat.of (restrictedStalkValuation f x)) ⟶ Y :=
  Spec.map (CommRingCat.ofHom (stalkToRestrictedValuation f x)) ≫ Y.fromSpecStalk (f x)

theorem restrictedValuationCenter_generic :
    Spec.map (CommRingCat.ofHom (restrictedStalkValuation f x).subtype) ≫
      restrictedValuationCenter f x = Y.fromSpecFunctionField := by
  rw [restrictedValuationCenter, ← Category.assoc, ← Spec.map_comp]
  exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes (f x))

theorem restrictedValuationCenter_closedPoint :
    restrictedValuationCenter f x (IsLocalRing.closedPoint (restrictedStalkValuation f x)) = f x := by
  rw [restrictedValuationCenter, Scheme.Hom.comp_apply]
  change Y.fromSpecStalk (f x)
    (PrimeSpectrum.comap (stalkToRestrictedValuation f x)
      (IsLocalRing.closedPoint (restrictedStalkValuation f x))) = f x
  rw [IsLocalRing.comap_closedPoint, Scheme.fromSpecStalk_closedPoint]

section GroundField

variable {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
  (q : Y ⟶ Spec (CommRingCat.of k))

/-- The standard ground field map on the restricted valuation. -/
def restrictedValuationBase : k →+* restrictedStalkValuation f x :=
  (stalkToRestrictedValuation f x).comp (baseToStalk q (f x))

theorem restrictedValuationCenter_over :
    restrictedValuationCenter f x ≫ q = Spec.map (CommRingCat.ofHom (restrictedValuationBase f x q)) := by
  rw [restrictedValuationCenter, Category.assoc, ← specMap_baseToStalk,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

theorem restrictedValuationBase_toFunctionField :
    (restrictedStalkValuation f x).subtype.comp (restrictedValuationBase f x q) = baseToFunctionField q := by
  exact baseToStalk_field_comp q (f x)

omit [IsIntegral X] [ValuationRing (X.presheaf.stalk x)] in
theorem baseToStalk_eq_appTop_germ :
    CommRingCat.ofHom (baseToStalk p x) =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appTop ≫ X.presheaf.germ ⊤ x trivial := by
  let e := Scheme.ΓSpecIso (X.presheaf.stalk x)
  apply (cancel_mono e.inv).mp
  change Spec.preimage (X.fromSpecStalk x ≫ p) ≫ e.inv = _
  rw [Scheme.ΓSpecIso_inv_naturality, Spec.map_preimage, Scheme.Hom.comp_appTop,
    Scheme.fromSpecStalk_appTop]
  simp [e]

omit [IsIntegral X] [ValuationRing (X.presheaf.stalk x)] in
theorem residue_comp_baseToStalk :
    (X.residue x).hom.comp (baseToStalk p x) = Scheme.residueFieldHomOfOver p x := by
  have h := congrArg (· ≫ X.residue x) (baseToStalk_eq_appTop_germ x p)
  have he := congrArg CommRingCat.Hom.hom h
  simpa only [Category.assoc, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
    Scheme.residueFieldHomOfOver] using he

theorem dominantFunctionFieldMap_base (h : f ≫ q = p) :
    (dominantFunctionFieldMap f).hom.comp (baseToFunctionField q) = baseToFunctionField p := by
  apply_fun fun g : k →+* X.functionField ↦ Spec.map (CommRingCat.ofHom g)
  · dsimp only
    rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_hom, Spec.map_comp,
      baseToFunctionField, specMap_baseToStalk,
      ← Category.assoc, SpecMap_functionFieldMap_fromSpecStalk, Category.assoc, h,
      baseToFunctionField, specMap_baseToStalk]
  · intro a b hab
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hab)

/-- The algebra on the function field defined by the ground field structure. -/
abbrev functionFieldAlgebra : Algebra k X.functionField := (baseToFunctionField p).toAlgebra

theorem functionFieldTrdeg_eq_genericResidue :
    let : Algebra k X.functionField := functionFieldAlgebra p
    trdeg k X.functionField = Scheme.residueFieldTrdeg p (genericPoint X) := by
  let η := genericPoint X
  let : Algebra k X.functionField := functionFieldAlgebra p
  let : Algebra k (X.residueField η) := (Scheme.residueFieldHomOfOver p η).toAlgebra
  let e : X.functionField ≃ₐ[k] X.residueField η :=
    { RingEquiv.ofBijective (X.residue η).hom
        ⟨RingHom.injective _, IsLocalRing.residue_surjective⟩ with
      commutes' a := by
        change (X.residue η).hom (baseToStalk p η a) = Scheme.residueFieldHomOfOver p η a
        exact congrArg (fun j : k →+* X.residueField η ↦ j a) (residue_comp_baseToStalk η p) }
  exact e.trdeg_eq

/-- The ground field algebra on the residue field of the restricted valuation. -/
abbrev restrictedValuationResidueAlgebra : Algebra k (ResidueField (restrictedStalkValuation f x)) :=
  ((residue (restrictedStalkValuation f x)).comp (restrictedValuationBase f x q)).toAlgebra

/-- The residue transcendence degree of the restricted valuation. -/
def restrictedValuationResidueTrdeg : Cardinal.{u} :=
  let : Algebra k (ResidueField (restrictedStalkValuation f x)) :=
    restrictedValuationResidueAlgebra f x q
  trdeg k (ResidueField (restrictedStalkValuation f x))

private abbrev sourceStalkValuationBase : k →+* sourceStalkValuation x :=
  (stalkEquivImage X x).toRingHom.comp (baseToStalk p x)

private theorem sourceStalkValuationResidueTrdeg :
    let : Algebra k (ResidueField (sourceStalkValuation x)) :=
      ((residue (sourceStalkValuation x)).comp (sourceStalkValuationBase x p)).toAlgebra
    trdeg k (ResidueField (sourceStalkValuation x)) = Scheme.residueFieldTrdeg p x := by
  let B := sourceStalkValuation x
  let : Algebra k (X.residueField x) := (Scheme.residueFieldHomOfOver p x).toAlgebra
  let : Algebra k (ResidueField B) :=
    ((residue B).comp (sourceStalkValuationBase x p)).toAlgebra
  let e : X.presheaf.stalk x ≃+* B := stalkEquivImage X x
  have : IsLocalHom e.toRingHom := ⟨fun a ha ↦ by simpa using ha⟩
  let eκ : X.residueField x ≃ₐ[k] ResidueField B :=
    { ResidueField.mapEquiv e with
      commutes' a := by
        change ResidueField.map e.toRingHom (Scheme.residueFieldHomOfOver p x a) =
          residue B (e (baseToStalk p x a))
        have h := congrArg (fun j : k →+* X.residueField x ↦ j a) (residue_comp_baseToStalk x p)
        rw [← h]
        exact ResidueField.map_residue e.toRingHom _ }
  exact eκ.trdeg_eq.symm

set_option maxHeartbeats 1200000 in
/-- Given a source valuation point of residue transcendence degree at most one
below the generic degree, the restricted valuation on the target has the same
bound relative to the target generic degree. -/
theorem restrictedValuationResidueTrdeg_le_one_drop [LocallyOfFiniteType p]
    (h : f ≫ q = p)
    (hx : Scheme.residueFieldTrdeg p (genericPoint X) ≤ Scheme.residueFieldTrdeg p x + 1) :
    Scheme.residueFieldTrdeg q (genericPoint Y) ≤ restrictedValuationResidueTrdeg f x q + 1 := by
  let B := sourceStalkValuation x
  let V := restrictedStalkValuation f x
  let : Algebra k Y.functionField := functionFieldAlgebra q
  let : Algebra k X.functionField := functionFieldAlgebra p
  let : Algebra Y.functionField X.functionField := (dominantFunctionFieldMap f).hom.toAlgebra
  have : IsScalarTower k Y.functionField X.functionField :=
    IsScalarTower.of_algebraMap_eq' (dominantFunctionFieldMap_base f p q h).symm
  let : Algebra k (ResidueField V) := restrictedValuationResidueAlgebra f x q
  let : Algebra k (ResidueField B) :=
    ((residue B).comp (sourceStalkValuationBase x p)).toAlgebra
  let : Algebra (ResidueField V) (ResidueField B) := valuationComapResidueAlgebra B
  let j : V →+* B := valuationComapHom B (dominantFunctionFieldMap f).hom
  have : IsLocalHom j := inferInstanceAs (IsLocalHom
    (valuationComapHom B (dominantFunctionFieldMap f).hom))
  have hj : j.comp (restrictedValuationBase f x q) = sourceStalkValuationBase x p := by
    ext a
    change (dominantFunctionFieldMap f).hom
        ((restrictedStalkValuation f x).subtype (restrictedValuationBase f x q a)) =
      algebraMap (X.presheaf.stalk x) X.functionField (baseToStalk p x a)
    have hq := congrArg (fun m : k →+* Y.functionField ↦ m a)
      (restrictedValuationBase_toFunctionField f x q)
    have hfield := congrArg (fun m : k →+* X.functionField ↦ m a)
      (dominantFunctionFieldMap_base f p q h)
    have hp := congrArg (fun m : k →+* X.functionField ↦ m a)
      (baseToStalk_field_comp p x)
    simp only [RingHom.comp_apply] at hq hfield hp
    exact ((congrArg (dominantFunctionFieldMap f).hom hq).trans hfield).trans hp.symm
  have : IsScalarTower k (ResidueField V) (ResidueField B) :=
    IsScalarTower.of_algebraMap_eq' (by
      ext a
      change residue B (sourceStalkValuationBase x p a) =
        ResidueField.map j (residue V (restrictedValuationBase f x q a))
      rw [ResidueField.map_residue]
      exact congrArg (residue B) (congrArg (fun m : k →+* B ↦ m a) hj).symm)
  have hL : trdeg k X.functionField < Cardinal.aleph0 :=
    (functionFieldTrdeg_eq_genericResidue p).trans_lt
      (residueFieldTrdeg_lt_aleph0 (p := p) (genericPoint X))
  have ht := trdeg_add_eq k Y.functionField (A := X.functionField)
  have hKL : trdeg Y.functionField X.functionField < Cardinal.aleph0 :=
    (le_add_self.trans_eq ht).trans_lt hL
  have hres : trdeg (ResidueField V) (ResidueField B) ≤ trdeg Y.functionField X.functionField :=
    valuationResidueTranscendence B
  have : FaithfulSMul k (ResidueField V) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  have : FaithfulSMul (ResidueField V) (ResidueField B) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  have htr := trdeg_add_eq k (ResidueField V) (A := ResidueField B)
  rw [← functionFieldTrdeg_eq_genericResidue q,
    show restrictedValuationResidueTrdeg f x q = trdeg k (ResidueField V) from rfl]
  apply (Cardinal.add_le_add_iff_of_lt_aleph0 hKL).mp
  calc
    trdeg k Y.functionField + trdeg Y.functionField X.functionField =
        trdeg k X.functionField := ht
    _ ≤ trdeg k (ResidueField B) + 1 := by
      rwa [functionFieldTrdeg_eq_genericResidue p, sourceStalkValuationResidueTrdeg x p]
    _ = trdeg k (ResidueField V) + trdeg (ResidueField V) (ResidueField B) + 1 := by rw [htr]
    _ ≤ trdeg k (ResidueField V) + trdeg Y.functionField X.functionField + 1 := by
      gcongr
    _ = _ := by ac_rfl

end GroundField

end Langlands.AlgebraicGeometry
