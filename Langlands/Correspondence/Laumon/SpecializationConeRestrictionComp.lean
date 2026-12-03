import Langlands.Correspondence.Laumon.SpecializationConeExtendScalars
import Langlands.CategoryTheory.DerivedConeExchangePasting
import WeilConjectures.CategoryTheory.Adjunction.PushHomComp
import Langlands.CategoryTheory.UnitExchangePasting
import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategoryMate

/-!
# Composition of restriction of scalars on specialization cones
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Pretriangulated
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalHasDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidalStruct
attribute [-instance] CategoryTheory.Mod.instPreadditive

private theorem comp_map_inv_of_eq {C D : Type*} [Category* C] [Category* D]
    (P : C ⥤ D) {U V : C} (κ : U ≅ V) {A B C' : D}
    {x : A ⟶ P.obj V} {p : A ⟶ B} {q : B ⟶ C'} {r : C' ⟶ P.obj U}
    (h : x = p ≫ q ≫ r ≫ P.map κ.hom) : x ≫ P.map κ.inv = p ≫ q ≫ r := by
  rw [h, Category.assoc, Category.assoc, Category.assoc, ← P.map_comp, κ.hom_inv_id,
    P.map_id, Category.comp_id]

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme CategoryTheory.Functor

variable {Λ Λ' Λ'' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] [MonObj Λ''] [IsCommMonObj Λ'']
  (a : Λ ⟶ Λ') [IsMonHom a] (b : Λ' ⟶ Λ'') [IsMonHom b] (c : Λ ⟶ Λ'') [IsMonHom c]
  (hc : a ≫ b = c)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- The pullback commutation with restriction of scalars for a composite coefficient map
is the pasting of the two commutations. -/
theorem comapUpperStarIso_hom_app_paste {X Y : Scheme.{u}} (p : X ⟶ Y)
    (N : Mod (Sheaf (ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ'' Y)) :
    (comapUpperStarIso c p).hom.app N ≫ (p)^*⟦Λ⟧.map ((comapCoefficientMapCompIso a b c hc Y).inv.app N) =
      (comapCoefficientMapCompIso a b c hc X).inv.app ((p)^*⟦Λ''⟧.obj N) ≫
        (Mod.comap (coefficientMap a X)).map ((comapUpperStarIso b p).hom.app N) ≫
        (comapUpperStarIso a p).hom.app ((Mod.comap (coefficientMap b Y)).obj N) := by
  let ja := upperStarLowerStarAdjunction Λ p
  let jb := upperStarLowerStarAdjunction Λ' p
  let jc := upperStarLowerStarAdjunction Λ'' p
  let ut := (comapCoefficientMapCompIso a b c hc Y).inv
  let ug := (comapCoefficientMapCompIso a b c hc X).inv
  let ca := (comapUpperStarIso a p).symm
  let cb := (comapUpperStarIso b p).symm
  let cc := (comapUpperStarIso c p).symm
  have ma : mateEquiv jb ja ca.hom = (comapLowerStarIso a p).hom :=
    (Adjunction.isMateSquare_iff _ _ _ _).1 (isMateSquare_comapUpperStarIso_comapLowerStarIso a p)
  have mb : mateEquiv jc jb cb.hom = (comapLowerStarIso b p).hom :=
    (Adjunction.isMateSquare_iff _ _ _ _).1 (isMateSquare_comapUpperStarIso_comapLowerStarIso b p)
  have mc : mateEquiv jc ja cc.hom = (comapLowerStarIso c p).hom :=
    (Adjunction.isMateSquare_iff _ _ _ _).1 (isMateSquare_comapUpperStarIso_comapLowerStarIso c p)
  have hm (M : Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ'' X)) :
      (mateEquiv jc ja cc.hom).app M ≫ (p)_*⟦Λ⟧.map (ug.app M) =
        ut.app ((p)_*⟦Λ''⟧.obj M) ≫
          (Mod.comap (coefficientMap a Y)).map ((mateEquiv jc jb cb.hom).app M) ≫
          (mateEquiv jb ja ca.hom).app ((Mod.comap (coefficientMap b X)).obj M) := by
    rw [ma, mb, mc]
    exact comp_map_inv_of_eq (p)_*⟦Λ⟧ ((comapCoefficientMapCompIso a b c hc X).app M)
      (comapLowerStarIso_hom_app_of_comp_eq a b c p hc M)
  have hv := Langlands.DerivedCone.mateEquiv_app_paste_along_converse jc jb ja ca.hom cb.hom cc.hom
    ut ug hm
  exact Langlands.DerivedCone.unitExchange_inverse_paste ca cb cc ut ug hv N

/-- The composition isomorphism for the derived restrictions along `a` and `b`. -/
abbrev coefficientRestrictionCompIso (X : Scheme.{u}) :=
  Mod.mapDerivedCategoryComapCompIso (coefficientMap a X) (coefficientMap b X) (coefficientMap c X)
    (coefficientMap_comp_eq a b c hc X)

omit [IsCommMonObj Λ] [IsCommMonObj Λ'] [IsCommMonObj Λ''] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- The comparison of derived restrictions along a composite coefficient map is computed
by the ordinary comparison on localized complexes. -/
theorem coefficientRestrictionCompIso_inv_app_Q (X : Scheme.{u})
    (K : CochainComplex (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ'' X)) ℤ) :
    (coefficientRestrictionCompIso a b c hc X).inv.app (DerivedCategory.Q.obj K) ≫
        D(Mod.comap (coefficientMap a X)).map
          ((Mod.comap (coefficientMap b X)).mapDerivedCategoryFactors.hom.app K) ≫
        (Mod.comap (coefficientMap a X)).mapDerivedCategoryFactors.hom.app
          (((Mod.comap (coefficientMap b X)).mapHomologicalComplex (.up ℤ)).obj K) =
      (Mod.comap (coefficientMap c X)).mapDerivedCategoryFactors.hom.app K ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (comapCoefficientMapCompIso a b c hc X).inv (.up ℤ)).app K) := by
  simp only [coefficientRestrictionCompIso, Mod.mapDerivedCategoryComapCompIso, Iso.trans_inv,
    NatTrans.comp_app, Category.assoc, mapDerivedCategoryCompIso_hom_app_factors,
    ← mapDerivedCategoryNatIso_symm, mapDerivedCategoryNatIso_fac]
  rfl

end AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing Langlands.DerivedCone
open CategoryTheory.Functor

local instance (Z : Scheme.{u}) : SymmetricCategory (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1}) :=
  proEtSheafSymmetricCategory Z

variable {Λ Λ' Λ'' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] [MonObj Λ''] [IsCommMonObj Λ'']
  (a : Λ ⟶ Λ') [IsMonHom a] (b : Λ' ⟶ Λ'') [IsMonHom b] (c : Λ ⟶ Λ'') [IsMonHom c]
  (hc : a ≫ b = c) {T S G : Scheme.{u}} (i : S ⟶ T) (j : G ⟶ T)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- The restriction exchanges on the third vertices of specialization triangles compose. -/
theorem specializationConeRestriction_comp_hom₃
    (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1}) (condensedRingObj Λ'' T))) :
    ((specializationConeRestriction c i j).app K).hom₃ ≫
        ((derivedConeTriangle (genUnit Λ i j)).map
          ((coefficientRestrictionCompIso a b c hc T).inv.app K)).hom₃ =
      (coefficientRestrictionCompIso a b c hc S).inv.app
          ((derivedConeTriangle (genUnit Λ'' i j)).obj K).obj₃ ≫
        D(Mod.comap (coefficientMap a S)).map ((specializationConeRestriction b i j).app K).hom₃ ≫
        ((specializationConeRestriction a i j).app (D(Mod.comap (coefficientMap b T)).obj K)).hom₃ := by
  let ut := (comapCoefficientMapCompIso a b c hc T).inv
  let us := (comapCoefficientMapCompIso a b c hc S).inv
  let ug := (comapCoefficientMapCompIso a b c hc G).inv
  let ja := upperStarLowerStarAdjunction Λ j
  let jb := upperStarLowerStarAdjunction Λ' j
  let jc := upperStarLowerStarAdjunction Λ'' j
  have ha := comapUpperStarIso_hom_app_paste a b c hc i
  have hj := comapUpperStarIso_hom_app_paste a b c hc j
  have hji (N : Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1}) (condensedRingObj Λ'' T)) :
      (comapUpperStarIso c j).inv.app N ≫ ug.app ((j)^*⟦Λ''⟧.obj N) =
        (j)^*⟦Λ⟧.map (ut.app N) ≫ (comapUpperStarIso a j).inv.app ((Mod.comap (coefficientMap b T)).obj N) ≫
          (Mod.comap (coefficientMap a G)).map ((comapUpperStarIso b j).inv.app N) := by
    rw [← cancel_epi ((comapUpperStarIso c j).hom.app N), Iso.hom_inv_id_app_assoc, reassoc_of% (hj N),
      Iso.hom_inv_id_app_assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm.trans
      (congrArg (ug.app ((j)^*⟦Λ''⟧.obj N) ≫ ·)
        ((Mod.comap (coefficientMap a G)).map_id (((j)^*⟦Λ''⟧ ⋙ Mod.comap (coefficientMap b G)).obj N)).symm)
  have hb := unitExchangeSnd_paste_along jc jb ja (comapUpperStarIso a i).hom (comapUpperStarIso b i).hom
    (comapUpperStarIso c i).hom (comapUpperStarIso a j).symm (comapUpperStarIso b j).symm
    (comapUpperStarIso c j).symm ut us ug ha hji
  exact derivedConeTriangleExchangeWithUnit_comp_hom₃
    (genUnit Λ'' i j) (genUnit Λ' i j) (genUnit Λ i j)
    (Mod.comap (coefficientMap b T)) (Mod.comap (coefficientMap b S))
    (comapUpperStarIso b i).hom (restrictionSpecializationSnd b i j) (unitExchange_comm _ _ _ _)
    (Mod.comap (coefficientMap a T)) (Mod.comap (coefficientMap a S))
    (comapUpperStarIso a i).hom (restrictionSpecializationSnd a i j) (unitExchange_comm _ _ _ _)
    (Mod.comap (coefficientMap c T)) (Mod.comap (coefficientMap c S))
    (comapUpperStarIso c i).hom (restrictionSpecializationSnd c i j) (unitExchange_comm _ _ _ _)
    ut us
    (Mod.comap (coefficientMap b T)).mapDerivedCategoryFactors
    (Mod.comap (coefficientMap b S)).mapDerivedCategoryFactors
    (Mod.comap (coefficientMap a T)).mapDerivedCategoryFactors
    (Mod.comap (coefficientMap a S)).mapDerivedCategoryFactors
    (Mod.comap (coefficientMap c T)).mapDerivedCategoryFactors
    (Mod.comap (coefficientMap c S)).mapDerivedCategoryFactors
    (coefficientRestrictionCompIso a b c hc T).inv (coefficientRestrictionCompIso a b c hc S).inv
    ha hb (coefficientRestrictionCompIso_inv_app_Q a b c hc T)
    (coefficientRestrictionCompIso_inv_app_Q a b c hc S) K

section Extension

private theorem comp_comparison_iff {C D : Type*} [Category* C] [Category* D]
    (P : C ⥤ D) {U V : C} (κ : U ≅ V) {A B C' : D}
    (x : A ⟶ P.obj V) (p : A ⟶ B) (q : B ⟶ C') (r : C' ⟶ P.obj U) :
    x ≫ P.map κ.inv = p ≫ q ≫ r ↔ x = p ≫ q ≫ r ≫ P.map κ.hom := by
  constructor
  · intro h
    rw [← reassoc_of% h, ← P.map_comp, κ.inv_hom_id, P.map_id, Category.comp_id]
  · exact comp_map_inv_of_eq P κ

variable [WeaklyEtale j]

/-- The restriction isomorphism on the third vertices of the specialization triangles. -/
abbrev specializationConeThirdRestrictionIso
    (d : Λ ⟶ Λ') [IsMonHom d] :
    (derivedConeTriangle (genUnit Λ' i j) ⋙ Triangle.π₃) ⋙ D(Mod.comap (coefficientMap d S)) ≅
      D(Mod.comap (coefficientMap d T)) ⋙ (derivedConeTriangle (genUnit Λ i j) ⋙ Triangle.π₃) :=
  isoWhiskerRight (specializationConeRestrictionIso d i j) Triangle.π₃

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- The coefficient comparison on the third vertex is the mate of the inverse of the
restriction isomorphism on that vertex. -/
theorem specializationConeExtendScalars_hom₃_eq_pushHom
    (d : Λ ⟶ Λ') [IsMonHom d]
    (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1}) (condensedRingObj Λ T))) :
    ((specializationConeExtendScalars d i j).app K).hom₃ =
      (Adjunction.pushHomOfComapIso (coefficientAdjunction d T) (coefficientAdjunction d S)
        (specializationConeThirdRestrictionIso i j d)).app K :=
  triangleMate_hom₃ (coefficientAdjunction d T) (coefficientAdjunction d S)
    (specializationConeRestrictionIso d i j).inv K

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- Extension-of-scalars comparisons on third vertices are transitive for composite coefficient
maps. This is obtained by taking mates of the composition law for restriction. -/
theorem specializationConeExtendScalars_comp_hom₃
    (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1}) (condensedRingObj Λ T))) :
    ((specializationConeExtendScalars c i j).app K).hom₃ ≫
        ((derivedConeTriangle (genUnit Λ'' i j)).map ((coefficientChangeCompIso a b c hc T).hom.app K)).hom₃ =
      (coefficientChangeCompIso a b c hc S).hom.app ((derivedConeTriangle (genUnit Λ i j)).obj K).obj₃ ≫
        (L(Mod.extendScalars (coefficientMap b S))).map ((specializationConeExtendScalars a i j).app K).hom₃ ≫
        ((specializationConeExtendScalars b i j).app ((L(Mod.extendScalars (coefficientMap a T))).obj K)).hom₃ := by
  let P₁ := derivedConeTriangle (genUnit Λ i j) ⋙ Triangle.π₃
  let P₃ := derivedConeTriangle (genUnit Λ'' i j) ⋙ Triangle.π₃
  let κT := coefficientRestrictionCompIso a b c hc T
  let κS := coefficientRestrictionCompIso a b c hc S
  let ea := specializationConeThirdRestrictionIso i j a
  let eb := specializationConeThirdRestrictionIso i j b
  let ec := specializationConeThirdRestrictionIso i j c
  have h (K' : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1}) (condensedRingObj Λ'' T))) :
      ec.hom.app K' = κS.inv.app (P₃.obj K') ≫
        D(Mod.comap (coefficientMap a S)).map (eb.hom.app K') ≫
        ea.hom.app (D(Mod.comap (coefficientMap b T)).obj K') ≫ P₁.map (κT.hom.app K') := by
    have he : ec.hom.app K' ≫ P₁.map (κT.inv.app K') = κS.inv.app (P₃.obj K') ≫
        D(Mod.comap (coefficientMap a S)).map (eb.hom.app K') ≫
        ea.hom.app (D(Mod.comap (coefficientMap b T)).obj K') :=
      specializationConeRestriction_comp_hom₃ a b c hc i j K'
    exact (comp_comparison_iff P₁ (κT.app K') _ _ _ _).mp he
  have he := Adjunction.pushHomOfComapIso_app_eq_comp
    (coefficientAdjunction a T) (coefficientAdjunction b T) (coefficientAdjunction c T)
    (coefficientAdjunction a S) (coefficientAdjunction b S) (coefficientAdjunction c S)
    ea eb ec κT κS h K
  let θT := coefficientChangeCompIso a b c hc T
  let θS := coefficientChangeCompIso a b c hc S
  have h' : ((specializationConeExtendScalars c i j).app K).hom₃ =
      θS.hom.app (P₁.obj K) ≫
        (L(Mod.extendScalars (coefficientMap b S))).map ((specializationConeExtendScalars a i j).app K).hom₃ ≫
        ((specializationConeExtendScalars b i j).app ((L(Mod.extendScalars (coefficientMap a T))).obj K)).hom₃ ≫
        P₃.map (θT.inv.app K) := by
    rw [specializationConeExtendScalars_hom₃_eq_pushHom, specializationConeExtendScalars_hom₃_eq_pushHom,
      specializationConeExtendScalars_hom₃_eq_pushHom]
    exact he
  exact (comp_comparison_iff P₃ (θT.symm.app K) _ _ _ _).mpr h'

end Extension

end Langlands.Henniart.Laumon
