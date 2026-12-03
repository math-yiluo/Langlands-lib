import Langlands.Geometry.Building.TameDescent.UnramifiedUpperActionComparison
import Langlands.Geometry.Building.ScalarTorusUnitsFixApartment
import Langlands.GroupScheme.Rational.ParabolicPointConjugation

/-! # Units of the extended split torus fix the upper apartment -/

set_option autoImplicit false
set_option maxHeartbeats 300000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem baseChange_factor_to_chart
    {k L : Type u} [Field k] [Field L] [Algebra k L]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    {S T : CommGroupScheme (Spec (CommRingCat.of k))}
    {A : CommGroupScheme (Spec (CommRingCat.of L))}
    {i : S.toGrp ⟶ G} {j : T.toGrp ⟶ G} {f : S ⟶ T}
    {a : A.toGrp ⟶ baseChanged k L G}
    (t : A ≅ (CommGroupScheme.baseChange (baseMap k L)).obj T)
    (g : rationalPoints (baseChanged k L G))
    (hf : CommGroupScheme.groupHom f ≫ j = i)
    (ht : a ≫ ((baseChanged k L G).innerIso g).hom =
      CommGroupScheme.groupHom t.hom ≫ (GroupScheme.baseChange (baseMap k L)).map j) :
    CommGroupScheme.groupHom ((CommGroupScheme.baseChange (baseMap k L)).map f ≫ t.inv) ≫
        a ≫ ((baseChanged k L G).innerIso g).hom =
      (GroupScheme.baseChange (baseMap k L)).map i := by
  rw [ht]
  change (CommGroupScheme.groupHom ((CommGroupScheme.baseChange (baseMap k L)).map f) ≫
      CommGroupScheme.groupHom t.inv) ≫ CommGroupScheme.groupHom t.hom ≫
        (GroupScheme.baseChange (baseMap k L)).map j = _
  rw [Category.assoc, ← Category.assoc (CommGroupScheme.groupHom t.inv),
    ← hf, Functor.map_comp]
  change _ ≫ CommGroupScheme.groupHom (t.inv ≫ t.hom) ≫ _ = _
  rw [Iso.inv_hom_id]
  exact congrArg (CommGroupScheme.groupHom
    ((CommGroupScheme.baseChange (baseMap k L)).map f) ≫ ·) (Category.id_comp _)

private theorem map_smul_of_conjugate_factor
    {k : Type u} [Field k] {A H : GroupScheme (Spec (CommRingCat.of k))}
    {X : Type u} [MulAction (rationalPoints H) X] {z : X}
    {i j : A ⟶ H} {g : rationalPoints H} {s : rationalPoints A}
    (hf : j ≫ (H.innerIso g).hom = i) (hs : rationalPoints.map j s • z = z) :
    rationalPoints.map i s • (g • z) = g • z := by
  rw [← hf, rationalPoints.map_comp_apply, rationalPoints_map_innerIso]
  change (g * rationalPoints.map j s * g⁻¹) • (g • z) = g • z
  simp only [mul_smul, inv_smul_smul, hs]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem scalarUnits_fix_in_translated_chart
    {k L : Type u} [Field k] [Field L] [Algebra k L]
    {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom (baseChanged k L G).X.hom]
    (v : Valuation L (WithZero (Multiplicative ℤ)))
    (B : IntegerValuationBuildingData v (baseChanged k L G)) (i : S.toGrp ⟶ G)
    (g : rationalPoints (baseChanged k L G)) (y : B.Apartment)
    (f : (CommGroupScheme.baseChange (baseMap k L)).obj S ⟶ B.S)
    (hf : CommGroupScheme.groupHom f ≫ B.i ≫ ((baseChanged k L G).innerIso g).hom =
      (GroupScheme.baseChange (baseMap k L)).map i) :
    IsFixedByScalarTorusUnits k L v i (g • B.apartmentMap y) := by
  intro t ht
  have hfix := KPApartmentData.map_torusUnits_smul_apartmentMap
    (S := (CommGroupScheme.baseChange (baseMap k L)).obj S) (iT := B.i)
    v B.apartment B.centralizer B.isOmegaCompatible f t ht y
  exact map_smul_of_conjugate_factor ((Category.assoc _ _ _).trans hf) hfix

namespace KPBuildingDatum

section BaseApartment

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {D : KPBuildingDatum G} (P : D.UnramifiedFixedBuildingData)

local notation "K" => inertiaFixedField F

/-- Units of the extended split torus fix the upper image of the base
apartment. Use its special-torus chart from UR 2. -/
theorem UnramifiedFixedBuildingData.units_fix_emb_apartment (x : D.base.Apartment) :
    IsFixedByUnramifiedTorusUnits F D.base.i (P.emb (D.base.apartmentMap x)) := by
  obtain ⟨T, i, f, hf⟩ := (P.apartments 1).1
  obtain ⟨h, e, a, he, _, ha, _, _, _⟩ := (P.apartments 1).2 T i f hf
  let fK := (CommGroupScheme.baseChange (algebraBaseMap F K)).map f ≫ e.inv
  have hf' : CommGroupScheme.groupHom f ≫ i = D.base.i := by
    simpa only [innerIso_one_hom, Category.comp_id] using hf.2.2.1
  have hcomp := baseChange_factor_to_chart (k := F) (L := K) (G := G)
    (S := D.base.S) (T := T) (A := P.upper.S) (i := D.base.i) (j := i)
    (f := f) (a := P.upper.i) e h hf' he
  rw [← D.base.toValuationBuildingData.translatedApartmentMap_one x, ha]
  exact scalarUnits_fix_in_translated_chart (k := F) (L := K) (S := D.base.S) (G := G)
    (MaximalUnramified.valuation F) P.upper D.base.i h (a x) fK hcomp

end BaseApartment

end KPBuildingDatum
end Langlands.Geometry.Building
