import Langlands.Correspondence.Laumon.NearbyCycleCoefficients
import WeilConjectures.WeilSheaf.SmoothPurityCoefficientPullComp

/-!
# Composite coefficient changes and the push comparison

For a morphism of schemes `h : X ⟶ Y` and a coefficient change `a : Λ ⟶ Λ'` of commutative
condensed rings, weil-conjectures's `derivedUpperStarExtendScalarsPushHom a h` is the comparison
`Rh_* ⋙ T_a ⟶ T_a ⋙ Rh_*` of the derived pushforwards with the derived extensions of scalars
`T_a = L(Ext_a)`: the mate along `Lh^* ⊣ Rh_*` of the inverse of the (Pull) isomorphism
`P_a = derivedUpperStarExtendScalarsIso a h : Lh^* ⋙ T_a ≅ T_a ⋙ Lh^*`.

For `a ≫ b = c` and the transitivity isomorphisms `T_c ≅ T_a ⋙ T_b`
(`Mod.derivedExtendScalarsCompIso`), the (Pull) isomorphisms compose
(`derivedUpperStarExtendScalarsIso_hom_app_of_coefficient_comp`; restated with
`coefficientChangeCompIso` as `derivedUpperStarExtendScalarsIso_hom_app_coefficientChangeCompIso`).
Pasting mates along `Lh^* ⊣ Rh_*` turns this into the composition law of the push comparisons
(`derivedUpperStarExtendScalarsPushHom_app_coefficientChangeCompIso`): no flatness is assumed.
-/

noncomputable section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace CategoryTheory

/-- Composition of mates along a fixed adjunction for composite horizontal functors: if the
squares `Pc` and the pasting of `Pa` and `Pb` agree up to the isomorphisms `CT : TcT ≅ TaT ⋙ TbT`
and `CG : TcG ≅ TaG ⋙ TbG`, so do their mates. -/
theorem mateEquiv_app_comp_of_iso {CT CG CT' CG' CT'' CG'' : Type*} [Category CT]
    [Category CG] [Category CT'] [Category CG'] [Category CT''] [Category CG'']
    {Lj : CT ⥤ CG} {Rj : CG ⥤ CT} (adj : Lj ⊣ Rj) {Lj' : CT' ⥤ CG'} {Rj' : CG' ⥤ CT'}
    (adj' : Lj' ⊣ Rj') {Lj'' : CT'' ⥤ CG''} {Rj'' : CG'' ⥤ CT''} (adj'' : Lj'' ⊣ Rj'')
    {TaT : CT ⥤ CT'} {TaG : CG ⥤ CG'} {TbT : CT' ⥤ CT''} {TbG : CG' ⥤ CG''}
    {TcT : CT ⥤ CT''} {TcG : CG ⥤ CG''}
    (Pa : Lj ⋙ TaG ≅ TaT ⋙ Lj') (Pb : Lj' ⋙ TbG ≅ TbT ⋙ Lj'') (Pc : Lj ⋙ TcG ≅ TcT ⋙ Lj'')
    (CT_ : TcT ≅ TaT ⋙ TbT) (CG_ : TcG ≅ TaG ⋙ TbG)
    (h : ∀ K, Pc.hom.app K = CG_.hom.app (Lj.obj K) ≫ TbG.map (Pa.hom.app K) ≫
      Pb.hom.app (TaT.obj K) ≫ Lj''.map (CT_.inv.app K))
    (E : CG) :
    (mateEquiv adj adj'' Pc.inv).app E ≫ Rj''.map (CG_.hom.app E) =
      CT_.hom.app (Rj.obj E) ≫ TbT.map ((mateEquiv adj adj' Pa.inv).app E) ≫
        (mateEquiv adj' adj'' Pb.inv).app (TaG.obj E) := by
  have hinv : Pc.inv.app (Rj.obj E) ≫ CG_.hom.app (Lj.obj (Rj.obj E)) =
      Lj''.map (CT_.hom.app (Rj.obj E)) ≫ Pb.inv.app (TaT.obj (Rj.obj E)) ≫
        TbG.map (Pa.inv.app (Rj.obj E)) := by
    rw [← Iso.app_inv, Iso.inv_comp_eq, Iso.app_hom, h]
    simp only [Functor.comp_obj, Category.assoc, ← Lj''.map_comp_assoc, Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app_assoc, ← TbG.map_comp,
      Iso.hom_inv_id_app, Category.comp_id]
  apply (adj''.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  simp only [Functor.map_comp, Category.assoc, adj''.counit_naturality]
  rw [reassoc_of% (mateEquiv_counit adj adj'' Pc.inv E), CG_.hom.naturality,
    reassoc_of% hinv]
  simp only [Functor.comp_obj, Functor.comp_map]
  rw [mateEquiv_counit adj' adj'' Pb.inv]
  have hn := Pb.inv.naturality ((mateEquiv adj adj' Pa.inv).app E)
  simp only [Functor.comp_obj, Functor.comp_map] at hn
  rw [reassoc_of% hn, ← TbG.map_comp, ← TbG.map_comp, mateEquiv_counit adj adj' Pa.inv]

end CategoryTheory

open AlgebraicGeometry

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

variable {Λ Λ' Λ'' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}}
  [MonObj Λ] [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ']
  [MonObj Λ''] [IsCommMonObj Λ'']
  (a : Λ ⟶ Λ') [IsMonHom a] (b : Λ' ⟶ Λ'') [IsMonHom b]
  (c : Λ ⟶ Λ'') [IsMonHom c] {X Y : Scheme.{u}} (h : X ⟶ Y)

/-- **The pullback comparisons compose** along `a ≫ b = c`, written with
`coefficientChangeCompIso`. -/
theorem derivedUpperStarExtendScalarsIso_hom_app_coefficientChangeCompIso (hc : a ≫ b = c)
    (K : DerivedCategory
      (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y))) :
    (derivedUpperStarExtendScalarsIso c h).hom.app K =
      (coefficientChangeCompIso a b c hc X).hom.app (L((h)^*⟦Λ⟧).obj K) ≫
        L(Mod.extendScalars (coefficientMap b X)).map
          ((derivedUpperStarExtendScalarsIso a h).hom.app K) ≫
        (derivedUpperStarExtendScalarsIso b h).hom.app
          (L(Mod.extendScalars (coefficientMap a Y)).obj K) ≫
        L((h)^*⟦Λ''⟧).map ((coefficientChangeCompIso a b c hc Y).inv.app K) :=
  derivedUpperStarExtendScalarsIso_hom_app_of_coefficient_comp a b c h hc K

/-- **The push comparisons compose** along a composite coefficient change `a ≫ b = c`, for an
arbitrary morphism of schemes `h : X ⟶ Y`. -/
theorem derivedUpperStarExtendScalarsPushHom_app_coefficientChangeCompIso (hc : a ≫ b = c)
    (E : DerivedCategory
      (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))) :
    (derivedUpperStarExtendScalarsPushHom c h).app E ≫
        R((h)_*⟦Λ''⟧).map ((coefficientChangeCompIso a b c hc X).hom.app E) =
      (coefficientChangeCompIso a b c hc Y).hom.app (R((h)_*⟦Λ⟧).obj E) ≫
        L(Mod.extendScalars (coefficientMap b Y)).map
          ((derivedUpperStarExtendScalarsPushHom a h).app E) ≫
        (derivedUpperStarExtendScalarsPushHom b h).app
          (L(Mod.extendScalars (coefficientMap a X)).obj E) :=
  CategoryTheory.mateEquiv_app_comp_of_iso (derivedUpperStarLowerStarAdjunction Λ h)
    (derivedUpperStarLowerStarAdjunction Λ' h) (derivedUpperStarLowerStarAdjunction Λ'' h)
    (derivedUpperStarExtendScalarsIso a h) (derivedUpperStarExtendScalarsIso b h)
    (derivedUpperStarExtendScalarsIso c h) _ _
    (derivedUpperStarExtendScalarsIso_hom_app_coefficientChangeCompIso a b c h hc) E

end Langlands.Henniart.Laumon
