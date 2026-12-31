import Langlands.Representation.CuspidalInduction.ProperExit
import Langlands.GroupScheme.Rational.ParabolicAmbientTransport

/-! Rational conjugates of the actual proper radicals. Both the
factor through the parabolic and the geometric unipotent radical
are retained. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace CuspidalInduction
open Langlands Langlands.GroupScheme Cover
universe u
variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}

theorem RootMotion.through_map {X Y H : GroupScheme (Spec (CommRingCat.of F))} (i : X ⟶ Y) (j : Y ⟶ H)
    (x : rationalPoints X) : rationalPoints.map j (rationalPoints.map i x) = rationalPoints.map (i ≫ j) x :=
  Category.assoc x i.hom.hom j.hom.hom

theorem point_image_conjugate (i : H ⟶ G) (g : rationalPoints G) :
    (rationalPoints.map (i ≫ (G.innerIso g).hom)).range =
      (rationalPoints.map i).range.map (MulAut.conj g).toMonoidHom := by
  have e (x : rationalPoints H) :
      rationalPoints.map (i ≫ (G.innerIso g).hom) x =
        (MulAut.conj g).toMonoidHom (rationalPoints.map i x) := by
    rw [← RootMotion.through_map]
    change (rationalPoints.map i x) ≫ (G.innerIso g).hom.hom.hom = _
    rw [comp_innerIso_hom,constantPoint_self,MulEquiv.coe_toMonoidHom,MulAut.conj_apply]
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,⟨x,rfl⟩,(e x).symm⟩
  rintro ⟨_,⟨x,rfl⟩,rfl⟩
  exact ⟨x,e x⟩

theorem ProperPair.conjugate {P U : Subgroup (rationalPoints G)} (hu : ProperPair G P U)
    (g : rationalPoints G) :
    ProperPair G (P.map (MulAut.conj g).toMonoidHom) (U.map (MulAut.conj g).toMonoidHom) := by
  obtain ⟨Q,V,p,n,hp,proper,hn,rfl,rfl⟩ := hu
  refine ⟨Q,V,p ≫ (G.innerIso g).hom,n,hp.comp_iso _,?_,hn,?_,?_⟩
  · intro h
    apply proper
    have d : IsIso ((p ≫ (G.innerIso g).hom) ≫ (G.innerIso g).inv) := by infer_instance
    simpa only [Category.assoc,Iso.hom_inv_id,Category.comp_id] using d
  · exact (point_image_conjugate p g).symm
  rw [← Category.assoc,point_image_conjugate]

theorem radical_conjugate {U : Subgroup (rationalPoints G)} (hu : U ∈ radicals (ProperPair G))
    (g : rationalPoints G) : U.map (MulAut.conj g).toMonoidHom ∈ radicals (ProperPair G) := by
  obtain ⟨P,h⟩ := hu
  exact ⟨_,ProperPair.conjugate h g⟩

theorem MovesGroup.radical {g : rationalPoints G} {U V : Subgroup (rationalPoints G)}
    (mov : MovesGroup g U V) (hu : U ∈ radicals (ProperPair G)) : V ∈ radicals (ProperPair G) :=
  mov.eq_map ▸ radical_conjugate hu g

end CuspidalInduction
