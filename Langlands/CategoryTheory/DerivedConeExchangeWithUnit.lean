import Langlands.CategoryTheory.DerivedConeExchange
import Langlands.CategoryTheory.DerivedConeTriangleUnit

/-!
# Exchanges of derived cones via their computation units
-/

noncomputable section

universe w w'

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Pretriangulated

namespace Langlands.DerivedCone

open DerivedCategory CochainComplex CategoryTheory.Functor

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  [Abelian C] [Abelian D] [Abelian C'] [Abelian D']
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory C'] [HasDerivedCategory D']
  {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G)
  {F' G' : C' ⥤ D'} [F'.Additive] [G'.Additive] (τ' : F' ⟶ G')
  (t : C ⥤ C') [t.Additive] (s : D ⥤ D') [s.Additive]
  (a : F ⋙ s ⟶ t ⋙ F') (b : G ⋙ s ⟶ t ⋙ G')
  (comm : whiskerRight τ s ≫ b = a ≫ whiskerLeft t τ')
  {Lt : DerivedCategory C ⥤ DerivedCategory C'}
  (γt : Q ⋙ Lt ≅ t.mapHomologicalComplex (.up ℤ) ⋙ Q)
  {Ls : DerivedCategory D ⥤ DerivedCategory D'} [Ls.CommShift ℤ]
  (γs : Q ⋙ Ls ≅ s.mapHomologicalComplex (.up ℤ) ⋙ Q) [NatTrans.CommShift γs.hom ℤ]

/-- The exchange of cochain cone triangles followed by localization. -/
def localizedConeTriangleExchange :
    (mappingConeTriangleFunctor τ ⋙ Q.mapTriangle) ⋙ Ls.mapTriangle ⟶
      t.mapHomologicalComplex (.up ℤ) ⋙ mappingConeTriangleFunctor τ' ⋙ Q.mapTriangle :=
  whiskerLeft (mappingConeTriangleFunctor τ) (mapTriangleExchangeIso s γs).hom ≫
    whiskerRight (mappingConeTriangleExchange τ τ' t s a b comm) Q.mapTriangle

omit [HasDerivedCategory C] [HasDerivedCategory C'] in
theorem localizedConeTriangleExchange_hom₁ (K : CochainComplex C ℤ) :
    ((localizedConeTriangleExchange τ τ' t s a b comm γs).app K).hom₁ =
      γs.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
        Q.map ((NatTrans.mapHomologicalComplex a (.up ℤ)).app K) := by
  change (𝟙 _ ≫ γs.hom.app _ ≫ 𝟙 _) ≫ Q.map (𝟙 _ ≫ _) = _
  exact (congrArg (· ≫ _) ((Category.id_comp _).trans (Category.comp_id _))).trans
    (congrArg (fun φ => γs.hom.app _ ≫ Q.map φ) (Category.id_comp _))

omit [HasDerivedCategory C] [HasDerivedCategory C'] in
theorem localizedConeTriangleExchange_hom₂ (K : CochainComplex C ℤ) :
    ((localizedConeTriangleExchange τ τ' t s a b comm γs).app K).hom₂ =
      γs.hom.app ((G.mapHomologicalComplex (.up ℤ)).obj K) ≫
        Q.map ((NatTrans.mapHomologicalComplex b (.up ℤ)).app K) := by
  change (𝟙 _ ≫ γs.hom.app _ ≫ 𝟙 _) ≫ Q.map (𝟙 _ ≫ _) = _
  exact (congrArg (· ≫ _) ((Category.id_comp _).trans (Category.comp_id _))).trans
    (congrArg (fun φ => γs.hom.app _ ≫ Q.map φ) (Category.id_comp _))

omit [HasDerivedCategory C] [HasDerivedCategory C'] in
theorem localizedConeTriangleExchange_hom₃ (K : CochainComplex C ℤ) :
    ((localizedConeTriangleExchange τ τ' t s a b comm γs).app K).hom₃ =
      γs.hom.app ((mappingConeTriangleFunctor τ).obj K).obj₃ ≫
        Q.map ((mappingConeTriangleExchange τ τ' t s a b comm).app K).hom₃ := by
  change (𝟙 _ ≫ γs.hom.app _ ≫ 𝟙 _) ≫ Q.map _ = _
  rw [Category.id_comp, Category.comp_id]

section Descend

variable [HasKInjectiveResolutions C] [IsGrothendieckAbelian.{w'} C']

/-- An exchange of cochain cone triangles induces an exchange of derived cone triangles by
applying the target computation unit to the image of each K-injective representative. -/
def derivedConeTriangleExchangeWithUnit :
    derivedConeTriangle τ ⋙ Ls.mapTriangle ⟶ Lt ⋙ derivedConeTriangle τ' :=
  let L : KInjectives C ⥤ DerivedCategory C := KInjectives.ι ⋙ Q
  let E : L ⋙ (derivedConeTriangle τ ⋙ Ls.mapTriangle) ⟶ L ⋙ (Lt ⋙ derivedConeTriangle τ') :=
    whiskerRight (derivedConeTriangleFac τ).hom Ls.mapTriangle ≫
      whiskerLeft KInjectives.ι (localizedConeTriangleExchange τ τ' t s a b comm γs) ≫
      whiskerLeft (KInjectives.ι ⋙ t.mapHomologicalComplex (.up ℤ)) (derivedConeTriangleUnit τ') ≫
      whiskerLeft KInjectives.ι (whiskerRight γt.inv (derivedConeTriangle τ'))
  Localization.liftNatTrans L (KInjectives.quasiIso C)
    (L ⋙ (derivedConeTriangle τ ⋙ Ls.mapTriangle)) (L ⋙ (Lt ⋙ derivedConeTriangle τ')) _ _ E

/-- The exchange on a K-injective representative. -/
theorem derivedConeTriangleExchangeWithUnit_app (I : CochainComplex C ℤ) [I.IsKInjective] :
    (derivedConeTriangleExchangeWithUnit τ τ' t s a b comm γt γs).app (Q.obj I) =
      Ls.mapTriangle.map ((derivedConeTriangleFac τ).hom.app (KInjectives.mk I)) ≫
        (localizedConeTriangleExchange τ τ' t s a b comm γs).app I ≫
        (derivedConeTriangleUnit τ').app ((t.mapHomologicalComplex (.up ℤ)).obj I) ≫
        (derivedConeTriangle τ').map (γt.inv.app I) := by
  unfold derivedConeTriangleExchangeWithUnit
  refine (Localization.liftNatTrans_app (KInjectives.ι ⋙ Q) (KInjectives.quasiIso C)
    _ _ _ _ _ (KInjectives.mk I)).trans ?_
  simp only [Localization.Lifting.iso, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Category.comp_id]
  rfl

/-- When `t` preserves K-injectives, the exchange via computation units agrees with the exchange
computed entirely on K-injective representatives. -/
theorem derivedConeTriangleExchangeWithUnit_eq [t.PreservesKInjectiveComplexes] :
    derivedConeTriangleExchangeWithUnit τ τ' t s a b comm γt γs =
      derivedConeTriangleExchange τ τ' t s a b comm γt γs := by
  apply natTrans_ext_kInjective
  intro I _
  rw [derivedConeTriangleExchangeWithUnit_app, derivedConeTriangleExchange_app,
    derivedConeTriangleUnit_app_of_isKInjective]
  rfl

end Descend

section Computation

variable [IsGrothendieckAbelian.{w} C] [IsGrothendieckAbelian.{w'} C']

private theorem computation_cancel {A B D₀ : Type*} [Category* A] [Category* B] [Category* D₀]
    (H : A ⥤ B) (T : D₀ ⥤ B) {U V : A} {P Q' : D₀} {Y : B}
    (e : U ≅ V) (c : P ≅ Q') (u : H.obj U ⟶ Y) (v : Y ⟶ T.obj Q') :
    H.map e.hom ≫ (H.map e.inv ≫ u ≫ v ≫ T.map c.inv) ≫ T.map c.hom = u ≫ v := by
  rw [Category.assoc, ← H.map_comp_assoc, e.hom_inv_id, H.map_id, Category.id_comp,
    Category.assoc, Category.assoc, ← T.map_comp, c.inv_hom_id, T.map_id, Category.comp_id]

/-- On every cochain complex the derived exchange commutes with the computation units.
The equation continues to hold on complexes for which the computation unit is not invertible. -/
theorem derivedConeTriangleExchangeWithUnit_comp_unit_app (K : CochainComplex C ℤ) :
    Ls.mapTriangle.map ((derivedConeTriangleUnit τ).app K) ≫
        (derivedConeTriangleExchangeWithUnit τ τ' t s a b comm γt γs).app (Q.obj K) ≫
        (derivedConeTriangle τ').map (γt.hom.app K) =
      (localizedConeTriangleExchange τ τ' t s a b comm γs).app K ≫
        (derivedConeTriangleUnit τ').app ((t.mapHomologicalComplex (.up ℤ)).obj K) := by
  let H := t.mapHomologicalComplex (.up ℤ) ⋙ Q ⋙ derivedConeTriangle τ'
  let α : (mappingConeTriangleFunctor τ ⋙ Q.mapTriangle) ⋙ Ls.mapTriangle ⟶ H :=
    whiskerRight (derivedConeTriangleUnit τ) Ls.mapTriangle ≫
      whiskerLeft Q (derivedConeTriangleExchangeWithUnit τ τ' t s a b comm γt γs) ≫
      whiskerRight γt.hom (derivedConeTriangle τ')
  let β : (mappingConeTriangleFunctor τ ⋙ Q.mapTriangle) ⋙ Ls.mapTriangle ⟶ H :=
    localizedConeTriangleExchange τ τ' t s a b comm γs ≫
      whiskerLeft (t.mapHomologicalComplex (.up ℤ)) (derivedConeTriangleUnit τ')
  change α.app K = β.app K
  have hinj (I : CochainComplex C ℤ) [I.IsKInjective] : α.app I = β.app I := by
    exact (congrArg₂
      (fun d e => Ls.mapTriangle.map d ≫ e ≫ (derivedConeTriangle τ').map (γt.hom.app I))
      (derivedConeTriangleUnit_app_of_isKInjective τ I)
      (derivedConeTriangleExchangeWithUnit_app τ τ' t s a b comm γt γs I)).trans
        (computation_cancel Ls.mapTriangle (derivedConeTriangle τ')
          ((derivedConeTriangleFac τ).symm.app (KInjectives.mk I)) (γt.app I) _ _)
  let ρ := (toKInjectiveResolution.{w} C).app K
  have : QuasiIso ρ := (monoQuasiIso_toKInjectiveResolution_app.{w} C K).2
  have hs : IsIso ((Q ⋙ Lt).map ρ) := Lt.map_isIso (Q.map ρ)
  have hs' := (NatIso.isIso_map_iff γt ρ).1 hs
  have : IsIso (H.map ρ) := (derivedConeTriangle τ').map_isIso
    ((t.mapHomologicalComplex (.up ℤ) ⋙ Q).map ρ)
  apply (cancel_mono (H.map ρ)).1
  rw [← α.naturality, ← β.naturality, hinj]

end Computation

end Langlands.DerivedCone
