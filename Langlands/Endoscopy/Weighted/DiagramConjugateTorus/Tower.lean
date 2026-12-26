import Langlands.Endoscopy.Weighted.DiagramConjugateTorus.Automorphism
import Langlands.Geometry.Building.Kottwitz.TorusNormNaturality
import Langlands.Geometry.Building.TameDescent.TowerAction
import Langlands.GroupScheme.Torus.AffineWeilInducedTransitivity

/-! # Realizing the conjugacy over an intermediate field

For a tower `F ⊆ L ⊆ K`, if the base changes of two closed subgroups `s` and `t` to `K` are
conjugate by the extension of an `L`-point `y`, then the base change of `s` to `L` is
isomorphic to that of `t` followed by conjugation by `y⁻¹` (`exists_iso_conj_of_tower`).
The images are compared after base change to `K` through the tower isomorphism
`towerBaseChangeIso`, and equal images descend along the fpqc extension `L → K`. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.DiagramConjugateTorus

open GroupScheme LocalGalois.Separable GaloisPointComparison

set_option backward.isDefEq.respectTransparency false

universe u

section Tower

variable {F : Type u} [Field F] (L K : Type u) [Field L] [Field K] [Algebra F L] [Algebra F K]
  [Algebra L K] [IsScalarTower F L K]

/-- The extension to `K` of an `L`-point of the base change is the section over `K` of the
extended coefficient point. -/
theorem relativeRationalExtend_eq_sectionOver (G : GroupScheme (Spec (CommRingCat.of F)))
    (y : rationalPoints (baseChanged F L G)) :
    relativeRationalExtend F L K G y = GeometricLie.sectionOver K
      (GaloisPoint.relativeExtend F L K G (baseChangeCoeffEquiv F L G y)) := by
  rw [← coeffEquiv_symm_eq_sectionOver]
  apply (baseChangeCoeffEquiv F K G).injective
  rw [MulEquiv.apply_symm_apply, baseChangeCoeffEquiv_relativeRationalExtend]

/-- The conjugacy over `K` rewritten with the extension of the `L`-point. -/
theorem conjugatesTori_relativeRationalExtend {G : GroupScheme (Spec (CommRingCat.of F))}
    {S T : CommGroupScheme (Spec (CommRingCat.of F))} (s : S.toGrp ⟶ G) (t : T.toGrp ⟶ G)
    (y : rationalPoints (baseChanged F L G))
    (c : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj S ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
    (hc : GeometricLie.ConjugatesTori K s t
      (GaloisPoint.relativeExtend F L K G (baseChangeCoeffEquiv F L G y)) c) :
    CommGroupScheme.groupHom c.hom ≫ (GroupScheme.baseChange (baseMap F K)).map t =
      (GroupScheme.baseChange (baseMap F K)).map s ≫
        ((baseChanged F K G).innerIso (relativeRationalExtend F L K G y)).hom := by
  rw [relativeRationalExtend_eq_sectionOver]
  exact hc

omit [Algebra F K] [IsScalarTower F L K] in
/-- The base change from `L` to `K` of an inner automorphism is the inner automorphism of the
extended point. -/
theorem baseChange_innerIso_hom_eq_rationalExtend (G : GroupScheme (Spec (CommRingCat.of F)))
    (y : rationalPoints (baseChanged F L G)) :
    (GroupScheme.baseChange (baseMap L K)).map ((baseChanged F L G).innerIso y).hom =
      ((baseChanged L K (baseChanged F L G)).innerIso
        (rationalExtend L K (baseChanged F L G) y)).hom := by
  rw [baseChange_innerIso_hom, ← rationalExtend_eq_baseChangeBasePoint L K (baseChanged F L G)]

/-- The tower isomorphism intertwines inner automorphisms at corresponding points. -/
theorem towerBaseChangeIso_comp_innerIso_map (G : GroupScheme (Spec (CommRingCat.of F)))
    (y : rationalPoints (baseChanged F L G)) :
    (towerBaseChangeIso F L K G).hom ≫ ((baseChanged F K G).innerIso
        (rationalPoints.map (towerBaseChangeIso F L K G).hom
          (rationalExtend L K (baseChanged F L G) y))).hom =
      ((baseChanged L K (baseChanged F L G)).innerIso
        (rationalExtend L K (baseChanged F L G) y)).hom ≫ (towerBaseChangeIso F L K G).hom :=
  comp_innerIso_hom_comp _ _

/-- The tower isomorphism intertwines the inner automorphism of an extended point over
`L ⊆ K` with that of its relative extension over `F ⊆ K`. -/
theorem innerIso_rationalExtend_comp_towerBaseChangeIso (G : GroupScheme (Spec (CommRingCat.of F)))
    (y : rationalPoints (baseChanged F L G)) :
    ((baseChanged L K (baseChanged F L G)).innerIso
        (rationalExtend L K (baseChanged F L G) y)).hom ≫ (towerBaseChangeIso F L K G).hom =
      (towerBaseChangeIso F L K G).hom ≫
        ((baseChanged F K G).innerIso (relativeRationalExtend F L K G y)).hom := by
  rw [← towerBaseChangeIso_comp_innerIso_map, towerBaseChangeIso_map_rationalExtend]

/-- Base change from `L` to `K` of an inner automorphism, transported by the tower
isomorphism. -/
theorem baseChange_innerIso_hom_comp_towerBaseChangeIso (G : GroupScheme (Spec (CommRingCat.of F)))
    (y : rationalPoints (baseChanged F L G)) :
    (GroupScheme.baseChange (baseMap L K)).map ((baseChanged F L G).innerIso y).hom ≫
        (towerBaseChangeIso F L K G).hom =
      (towerBaseChangeIso F L K G).hom ≫
        ((baseChanged F K G).innerIso (relativeRationalExtend F L K G y)).hom := by
  rw [baseChange_innerIso_hom_eq_rationalExtend, innerIso_rationalExtend_comp_towerBaseChangeIso]

/-- The inverse form of `baseChange_innerIso_hom_comp_towerBaseChangeIso`. -/
theorem baseChange_innerIso_inv_comp_towerBaseChangeIso (G : GroupScheme (Spec (CommRingCat.of F)))
    (y : rationalPoints (baseChanged F L G)) :
    (GroupScheme.baseChange (baseMap L K)).map ((baseChanged F L G).innerIso y).inv ≫
        (towerBaseChangeIso F L K G).hom =
      (towerBaseChangeIso F L K G).hom ≫
        ((baseChanged F K G).innerIso (relativeRationalExtend F L K G y)).inv := by
  rw [Iso.eq_comp_inv, Category.assoc, ← baseChange_innerIso_hom_comp_towerBaseChangeIso, ← Category.assoc, ← Functor.map_comp,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- The base change of `s` to `K` as the conjugate of that of `t` by the extended point. -/
theorem baseChange_map_eq_of_conjugatesTori {G : GroupScheme (Spec (CommRingCat.of F))}
    {S T : CommGroupScheme (Spec (CommRingCat.of F))} (s : S.toGrp ⟶ G) (t : T.toGrp ⟶ G)
    (y : rationalPoints (baseChanged F L G))
    (c : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj S ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
    (hc : GeometricLie.ConjugatesTori K s t
      (GaloisPoint.relativeExtend F L K G (baseChangeCoeffEquiv F L G y)) c) :
    (GroupScheme.baseChange (baseMap F K)).map s = (CommGroupScheme.toGrpIso c).hom ≫
      (GroupScheme.baseChange (baseMap F K)).map t ≫
        ((baseChanged F K G).innerIso (relativeRationalExtend F L K G y)).inv := by
  have h := conjugatesTori_relativeRationalExtend L K s t y c hc
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact h.symm

/-- The base change from `L` to `K` of the conjugated subgroup over `L`, transported by the
tower isomorphism. -/
theorem baseChange_conj_comp_towerBaseChangeIso {G : GroupScheme (Spec (CommRingCat.of F))}
    {T : GroupScheme (Spec (CommRingCat.of F))} (t : T ⟶ G)
    (y : rationalPoints (baseChanged F L G)) :
    (GroupScheme.baseChange (baseMap L K)).map
        ((GroupScheme.baseChange (baseMap F L)).map t ≫ ((baseChanged F L G).innerIso y).inv) ≫
        (towerBaseChangeIso F L K G).hom =
      (towerBaseChangeIso F L K T).hom ≫ (GroupScheme.baseChange (baseMap F K)).map t ≫
        ((baseChanged F K G).innerIso (relativeRationalExtend F L K G y)).inv := by
  rw [Functor.map_comp, Category.assoc, baseChange_innerIso_inv_comp_towerBaseChangeIso, ← Category.assoc,
    Langlands.Geometry.Building.Kottwitz.towerBaseChangeIso_natural F L K t, Category.assoc]

/-- After base change from `L` to `K`, the image of `s` is the image of the conjugate of `t`. -/
theorem range_towerBaseChange_eq_of_conjugatesTori {G : GroupScheme (Spec (CommRingCat.of F))}
    {S T : CommGroupScheme (Spec (CommRingCat.of F))} (s : S.toGrp ⟶ G) (t : T.toGrp ⟶ G)
    (y : rationalPoints (baseChanged F L G))
    (c : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj S ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
    (hc : GeometricLie.ConjugatesTori K s t
      (GaloisPoint.relativeExtend F L K G (baseChangeCoeffEquiv F L G y)) c) :
    SubgroupFunctor.range ((GroupScheme.baseChange (baseMap L K)).map
        ((GroupScheme.baseChange (baseMap F L)).map s)) =
      SubgroupFunctor.range ((GroupScheme.baseChange (baseMap L K)).map
        ((GroupScheme.baseChange (baseMap F L)).map t ≫ ((baseChanged F L G).innerIso y).inv)) := by
  rw [← SubgroupFunctor.range_comp_iso_eq_iff _ _ (towerBaseChangeIso F L K G),
    Langlands.Geometry.Building.Kottwitz.towerBaseChangeIso_natural F L K s, baseChange_conj_comp_towerBaseChangeIso,
    SubgroupFunctor.range_iso_comp, SubgroupFunctor.range_iso_comp, baseChange_map_eq_of_conjugatesTori L K s t y c hc,
    SubgroupFunctor.range_iso_comp]

/-- Over `L`, the image of `s` is the image of the conjugate of `t` by the `L`-point. -/
theorem range_baseChange_eq_of_conjugatesTori {G : GroupScheme (Spec (CommRingCat.of F))}
    {S T : CommGroupScheme (Spec (CommRingCat.of F))} (s : S.toGrp ⟶ G) (t : T.toGrp ⟶ G)
    (hs : IsClosedSubgroup s) (ht : IsClosedSubgroup t)
    (y : rationalPoints (baseChanged F L G))
    (c : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj S ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
    (hc : GeometricLie.ConjugatesTori K s t
      (GaloisPoint.relativeExtend F L K G (baseChangeCoeffEquiv F L G y)) c) :
    SubgroupFunctor.range ((GroupScheme.baseChange (baseMap F L)).map s) =
      SubgroupFunctor.range ((GroupScheme.baseChange (baseMap F L)).map t ≫
        ((baseChanged F L G).innerIso y).inv) := by
  have hs₁ : IsClosedSubgroup ((GroupScheme.baseChange (baseMap F L)).map s) :=
    IsClosedSubgroup.baseChange (baseMap F L) hs
  have ht₁ : IsClosedSubgroup ((GroupScheme.baseChange (baseMap F L)).map t) :=
    IsClosedSubgroup.baseChange (baseMap F L) ht
  have hs₂ : IsClosedSubgroup ((GroupScheme.baseChange (baseMap F L)).map t ≫
      ((baseChanged F L G).innerIso y).inv) :=
    IsClosedSubgroup.comp_iso ht₁ ((baseChanged F L G).innerIso y).symm
  obtain ⟨hsurj, hflat, hqc⟩ := fieldExtension_fpqc L K
  have : Mono ((GroupScheme.baseChange (baseMap F L)).map s).hom.hom := hs₁.mono_overHom
  have : Mono ((GroupScheme.baseChange (baseMap F L)).map t ≫
      ((baseChanged F L G).innerIso y).inv).hom.hom := hs₂.mono_overHom
  refine SubgroupFunctor.range_eq_of_baseChange_eq (algebraBaseMap L K) _ _ ?_
  rw [← SubgroupFunctor.range_baseChangeHom, ← SubgroupFunctor.range_baseChangeHom]
  exact range_towerBaseChange_eq_of_conjugatesTori L K s t y c hc

/-- Over an intermediate field `L` containing the conjugator, the conjugacy of the two tori
over `K` is already realized over `L`. -/
theorem exists_iso_conj_of_tower {G : GroupScheme (Spec (CommRingCat.of F))}
    {S T : CommGroupScheme (Spec (CommRingCat.of F))} (s : S.toGrp ⟶ G) (t : T.toGrp ⟶ G)
    (hs : IsClosedSubgroup s) (ht : IsClosedSubgroup t)
    (y : rationalPoints (baseChanged F L G))
    (c : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj S ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
    (hc : GeometricLie.ConjugatesTori K s t
      (GaloisPoint.relativeExtend F L K G (baseChangeCoeffEquiv F L G y)) c) :
    ∃ cL : baseChanged F L S.toGrp ≅ baseChanged F L T.toGrp,
      cL.hom ≫ (GroupScheme.baseChange (baseMap F L)).map t ≫
          ((baseChanged F L G).innerIso y⁻¹).hom =
        (GroupScheme.baseChange (baseMap F L)).map s := by
  have hs₁ : IsClosedSubgroup ((GroupScheme.baseChange (baseMap F L)).map s) :=
    IsClosedSubgroup.baseChange (baseMap F L) hs
  have ht₁ : IsClosedSubgroup ((GroupScheme.baseChange (baseMap F L)).map t) :=
    IsClosedSubgroup.baseChange (baseMap F L) ht
  have hs₂ : IsClosedSubgroup ((GroupScheme.baseChange (baseMap F L)).map t ≫
      ((baseChanged F L G).innerIso y).inv) :=
    IsClosedSubgroup.comp_iso ht₁ ((baseChanged F L G).innerIso y).symm
  have hrange := range_baseChange_eq_of_conjugatesTori L K s t hs ht y c hc
  refine ⟨hs₁.sourceIsoOfRangeEq hs₂ hrange, ?_⟩
  rw [innerIso_inv_hom]
  exact IsClosedSubgroup.sourceIsoOfRangeEq_hom_comp hs₁ hs₂ hrange

end Tower

end Langlands.Endoscopy.Weighted.DiagramConjugateTorus
