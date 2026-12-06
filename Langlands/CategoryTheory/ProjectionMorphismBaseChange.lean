import Langlands.CategoryTheory.DerivedUnitConeTensor
import Langlands.CategoryTheory.DerivedUnitConeExchange

/-!
# Base change of projection morphisms

For adjunctions `J ⊣ R` and `J' ⊣ R'` between monoidal categories and a square of lax monoidal
functors `T`, `g` with a monoidal comparison `c : T ⋙ J' ⟶ J ⋙ g`, the projection morphisms of
the two adjunctions are intertwined by the mate of `c` (`projectionMorphism_baseChange`). On
cochain complexes this gives the compatibility of the chain-level tensor comparison `unitChainB`
with the exchange `DerivedCone.unitExchangeSnd` (`unitChainB_unitExchangeSnd`).
-/

noncomputable section

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

open CategoryTheory Limits MonoidalCategory

namespace Langlands.DerivedTensorCone

section Counit

variable {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [MonoidalCategory 𝒞] [MonoidalCategory 𝒟]
  {F : 𝒟 ⥤ 𝒞} {G : 𝒞 ⥤ 𝒟} (adj : F ⊣ G)

/-- The image under an oplax monoidal left adjoint `F` of the projection morphism, followed by the
counit, is the comonoidal structure map of `F` followed by the counit tensored with the
identity. -/
theorem map_projectionMorphism_comp_counit_of_oplax [F.OplaxMonoidal] (A : 𝒞) (B : 𝒟) :
    F.map (adj.projectionMorphism A B) ≫ adj.counit.app (A ⊗ F.obj B) =
      Functor.OplaxMonoidal.δ F (G.obj A) B ≫ adj.counit.app A ▷ F.obj B := by
  rw [Adjunction.projectionMorphism]
  exact (Adjunction.homEquiv_counit adj _ _ _).symm.trans ((adj.homEquiv _ _).symm_apply_apply _)

end Counit

section BaseChange

variable {𝒳 𝒴 𝒳' 𝒴' : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒳'] [Category* 𝒴']
  [MonoidalCategory 𝒳] [MonoidalCategory 𝒴] [MonoidalCategory 𝒳'] [MonoidalCategory 𝒴']
  {J : 𝒳 ⥤ 𝒴} {R : 𝒴 ⥤ 𝒳} (adj : J ⊣ R) {J' : 𝒳' ⥤ 𝒴'} {R' : 𝒴' ⥤ 𝒳'} (adj' : J' ⊣ R')
  {T : 𝒳 ⥤ 𝒳'} {g : 𝒴 ⥤ 𝒴'}

/-- **Base change of the projection morphism.** For adjunctions `J ⊣ R` and `J' ⊣ R'` with `J`,
`J'` oplax monoidal, lax monoidal functors `T` and `g`, a transformation `c : T ⋙ J' ⟶ J ⋙ g`
compatible with the monoidal structures, and a transformation `m : R ⋙ T ⟶ g ⋙ R'` whose
transpose is `c` followed by `g` of the counit (the mate of `c`), the projection morphisms of the
two adjunctions are intertwined by `m`. -/
theorem projectionMorphism_baseChange [J.OplaxMonoidal] [J'.OplaxMonoidal] [T.LaxMonoidal]
    [g.LaxMonoidal] (c : T ⋙ J' ⟶ J ⋙ g) (m : R ⋙ T ⟶ g ⋙ R')
    (hc : ∀ X Y : 𝒳, J'.map (Functor.LaxMonoidal.μ T X Y) ≫ c.app (X ⊗ Y) ≫
        g.map (Functor.OplaxMonoidal.δ J X Y) =
      Functor.OplaxMonoidal.δ J' (T.obj X) (T.obj Y) ≫ (c.app X ⊗ₘ c.app Y) ≫
        Functor.LaxMonoidal.μ g (J.obj X) (J.obj Y))
    (hm : ∀ A : 𝒴, J'.map (m.app A) ≫ adj'.counit.app (g.obj A) =
      c.app (R.obj A) ≫ g.map (adj.counit.app A))
    (A : 𝒴) (X : 𝒳) :
    Functor.LaxMonoidal.μ T (R.obj A) X ≫ T.map (adj.projectionMorphism A X) ≫
        m.app (A ⊗ J.obj X) =
      (m.app A ▷ T.obj X) ≫ adj'.projectionMorphism (g.obj A) (T.obj X) ≫
        R'.map ((g.obj A ◁ c.app X) ≫ Functor.LaxMonoidal.μ g A (J.obj X)) := by
  apply (adj'.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  have hnat : J'.map (T.map (adj.projectionMorphism A X)) ≫ c.app (R.obj (A ⊗ J.obj X)) =
      c.app (R.obj A ⊗ X) ≫ g.map (J.map (adj.projectionMorphism A X)) :=
    c.naturality (adj.projectionMorphism A X)
  have hμg : Functor.LaxMonoidal.μ g (J.obj (R.obj A)) (J.obj X) ≫
      g.map (adj.counit.app A ▷ J.obj X) =
      g.map (adj.counit.app A) ▷ g.obj (J.obj X) ≫ Functor.LaxMonoidal.μ g A (J.obj X) :=
    (Functor.LaxMonoidal.μ_natural_left g (adj.counit.app A) (J.obj X)).symm
  have hδ : J'.map (m.app A ▷ T.obj X) ≫ Functor.OplaxMonoidal.δ J' (R'.obj (g.obj A)) (T.obj X) =
      Functor.OplaxMonoidal.δ J' (T.obj (R.obj A)) (T.obj X) ≫
        J'.map (m.app A) ▷ J'.obj (T.obj X) :=
    (Functor.OplaxMonoidal.δ_natural_left J' (m.app A) (T.obj X)).symm
  -- left-hand side
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hm (A ⊗ J.obj X),
    reassoc_of% hnat, ← g.map_comp, map_projectionMorphism_comp_counit_of_oplax adj A X, g.map_comp,
    reassoc_of% (hc (R.obj A) X), hμg]
  -- right-hand side
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    adj'.counit_naturality, reassoc_of% (map_projectionMorphism_comp_counit_of_oplax adj' (g.obj A) (T.obj X)),
    reassoc_of% hδ, ← comp_whiskerRight_assoc, hm A, comp_whiskerRight_assoc,
    ← whisker_exchange_assoc, MonoidalCategory.tensorHom_def, Category.assoc]
  rfl

variable {𝒵 𝒵' : Type*} [Category* 𝒵] [Category* 𝒵'] [MonoidalCategory 𝒵]
  [MonoidalCategory 𝒵'] {I : 𝒳 ⥤ 𝒵} {I' : 𝒳' ⥤ 𝒵'} {S : 𝒵 ⥤ 𝒵'}

/-- **Base change of the tensor comparison of a whiskered unit.** The comparison
`I R J K ⊗ I P ⟶ I R J (K ⊗ P)`, formed by the tensorator of `I`, the projection morphism of
`J ⊣ R` and the tensorator of `J`, is compatible with the exchange `a_{R J} ≫ I' (m_J ≫ R' c⁻¹)`
of the targets `I R J` and `I' R' J'`, for a monoidal transformation `a : I ⋙ S ⟶ T ⋙ I'`, a
monoidal isomorphism `c : T ⋙ J' ≅ J ⋙ g` and the mate `m` of `c.hom`. -/
theorem projectionChain_baseChange [J.Monoidal] [J'.Monoidal] [T.LaxMonoidal] [g.LaxMonoidal]
    [I.LaxMonoidal] [I'.LaxMonoidal] [S.LaxMonoidal]
    (a : I ⋙ S ⟶ T ⋙ I') (c : T ⋙ J' ≅ J ⋙ g) (m : R ⋙ T ⟶ g ⋙ R')
    (ha : ∀ X Y : 𝒳, Functor.LaxMonoidal.μ S (I.obj X) (I.obj Y) ≫
        S.map (Functor.LaxMonoidal.μ I X Y) ≫ a.app (X ⊗ Y) =
      (a.app X ⊗ₘ a.app Y) ≫ Functor.LaxMonoidal.μ I' (T.obj X) (T.obj Y) ≫
        I'.map (Functor.LaxMonoidal.μ T X Y))
    (hc : ∀ X Y : 𝒳, Functor.LaxMonoidal.μ g (J.obj X) (J.obj Y) ≫
        g.map (Functor.LaxMonoidal.μ J X Y) ≫ c.inv.app (X ⊗ Y) =
      (c.inv.app X ⊗ₘ c.inv.app Y) ≫ Functor.LaxMonoidal.μ J' (T.obj X) (T.obj Y) ≫
        J'.map (Functor.LaxMonoidal.μ T X Y))
    (hm : ∀ A : 𝒴, J'.map (m.app A) ≫ adj'.counit.app (g.obj A) =
      c.hom.app (R.obj A) ≫ g.map (adj.counit.app A))
    (K P : 𝒳) :
    Functor.LaxMonoidal.μ S (I.obj (R.obj (J.obj K))) (I.obj P) ≫
        S.map (Functor.LaxMonoidal.μ I (R.obj (J.obj K)) P ≫
          I.map (adj.projectionMorphism (J.obj K) P ≫ R.map (Functor.LaxMonoidal.μ J K P))) ≫
        a.app (R.obj (J.obj (K ⊗ P))) ≫
        I'.map (m.app (J.obj (K ⊗ P)) ≫ R'.map (c.inv.app (K ⊗ P))) =
      ((a.app (R.obj (J.obj K)) ≫ I'.map (m.app (J.obj K) ≫ R'.map (c.inv.app K))) ⊗ₘ
          a.app P) ≫
        (Functor.LaxMonoidal.μ I' (R'.obj (J'.obj (T.obj K))) (T.obj P) ≫
          I'.map (adj'.projectionMorphism (J'.obj (T.obj K)) (T.obj P) ≫
            R'.map (Functor.LaxMonoidal.μ J' (T.obj K) (T.obj P)))) ≫
        I'.map (R'.map (J'.map (Functor.LaxMonoidal.μ T K P))) := by
  -- the monoidality of `c.hom` in the form used by `projectionMorphism_baseChange`
  have hc' : ∀ X Y : 𝒳, J'.map (Functor.LaxMonoidal.μ T X Y) ≫ c.hom.app (X ⊗ Y) ≫
      g.map (Functor.OplaxMonoidal.δ J X Y) =
      Functor.OplaxMonoidal.δ J' (T.obj X) (T.obj Y) ≫ (c.hom.app X ⊗ₘ c.hom.app Y) ≫
        Functor.LaxMonoidal.μ g (J.obj X) (J.obj Y) := by
    intro X Y
    have h := hc X Y
    rw [← cancel_mono (g.map (Functor.LaxMonoidal.μ J X Y) ≫ c.inv.app (X ⊗ Y))]
    simp only [Category.assoc]
    rw [← g.map_comp_assoc, Functor.Monoidal.δ_μ, g.map_id, Category.id_comp,
      Iso.hom_inv_id_app]
    erw [Category.comp_id]
    rw [h, tensorHom_comp_tensorHom_assoc,
      Iso.hom_inv_id_app, Iso.hom_inv_id_app]
    erw [MonoidalCategory.id_tensorHom_id, Category.id_comp, Functor.Monoidal.δ_μ_assoc]
  have hnatm : T.map (R.map (Functor.LaxMonoidal.μ J K P)) ≫ m.app (J.obj (K ⊗ P)) =
      m.app (J.obj K ⊗ J.obj P) ≫ R'.map (g.map (Functor.LaxMonoidal.μ J K P)) :=
    m.naturality (Functor.LaxMonoidal.μ J K P)
  -- the identity in `𝒳'` behind both sides
  have key : Functor.LaxMonoidal.μ T (R.obj (J.obj K)) P ≫
      T.map (adj.projectionMorphism (J.obj K) P ≫ R.map (Functor.LaxMonoidal.μ J K P)) ≫
      m.app (J.obj (K ⊗ P)) ≫ R'.map (c.inv.app (K ⊗ P)) =
      ((m.app (J.obj K) ≫ R'.map (c.inv.app K)) ▷ T.obj P) ≫
        adj'.projectionMorphism (J'.obj (T.obj K)) (T.obj P) ≫
        R'.map (Functor.LaxMonoidal.μ J' (T.obj K) (T.obj P)) ≫
        R'.map (J'.map (Functor.LaxMonoidal.μ T K P)) := by
    rw [T.map_comp, Category.assoc, reassoc_of% hnatm,
      reassoc_of% (projectionMorphism_baseChange adj adj' c.hom m hc' hm (J.obj K) P),
      ← R'.map_comp, ← R'.map_comp, Category.assoc (_ ◁ c.hom.app P), hc K P,
      MonoidalCategory.tensorHom_def', Category.assoc (_ ◁ c.inv.app P)]
    erw [← whiskerLeft_comp_assoc]
    rw [Iso.hom_inv_id_app,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, R'.map_comp]
    erw [← Adjunction.projectionMorphism_natural_left_assoc]
    rw [comp_whiskerRight_assoc, R'.map_comp]
    rfl
  have hnata : S.map (I.map (adj.projectionMorphism (J.obj K) P ≫
        R.map (Functor.LaxMonoidal.μ J K P))) ≫ a.app (R.obj (J.obj (K ⊗ P))) =
      a.app (R.obj (J.obj K) ⊗ P) ≫ I'.map (T.map (adj.projectionMorphism (J.obj K) P ≫
        R.map (Functor.LaxMonoidal.μ J K P))) :=
    a.naturality _
  have hμI : Functor.LaxMonoidal.μ I' (T.obj (R.obj (J.obj K))) (T.obj P) ≫
      I'.map ((m.app (J.obj K) ≫ R'.map (c.inv.app K)) ▷ T.obj P) =
      I'.map (m.app (J.obj K) ≫ R'.map (c.inv.app K)) ▷ I'.obj (T.obj P) ≫
        Functor.LaxMonoidal.μ I' (R'.obj (J'.obj (T.obj K))) (T.obj P) :=
    (Functor.LaxMonoidal.μ_natural_left I' _ _).symm
  rw [S.map_comp, Category.assoc, reassoc_of% hnata, reassoc_of% (ha (R.obj (J.obj K)) P),
    ← I'.map_comp, ← I'.map_comp, key, ← tensorHom_comp_whiskerRight_assoc, I'.map_comp,
    reassoc_of% hμI]
  simp only [Functor.map_comp, Category.assoc, Functor.comp_obj]

end BaseChange

section Chain

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] [Abelian 𝒜] [IsGrothendieckAbelian.{v₁} 𝒜]
  [MonoidalCategory 𝒜] [MonoidalPreadditive 𝒜] [MonoidalClosed 𝒜] [BraidedCategory 𝒜]
  {𝒢 : Type u₂} [Category.{v₂} 𝒢] [Abelian 𝒢] [IsGrothendieckAbelian.{v₂} 𝒢]
  [MonoidalCategory 𝒢] [MonoidalPreadditive 𝒢] [MonoidalClosed 𝒢] [BraidedCategory 𝒢]
  {𝒮 : Type u₃} [Category.{v₃} 𝒮] [Abelian 𝒮] [IsGrothendieckAbelian.{v₃} 𝒮]
  [MonoidalCategory 𝒮] [MonoidalPreadditive 𝒮] [MonoidalClosed 𝒮] [BraidedCategory 𝒮]
  {𝒜' : Type u₄} [Category.{v₄} 𝒜'] [Abelian 𝒜'] [IsGrothendieckAbelian.{v₄} 𝒜']
  [MonoidalCategory 𝒜'] [MonoidalPreadditive 𝒜'] [MonoidalClosed 𝒜'] [BraidedCategory 𝒜']
  {𝒢' : Type u₅} [Category.{v₅} 𝒢'] [Abelian 𝒢'] [IsGrothendieckAbelian.{v₅} 𝒢']
  [MonoidalCategory 𝒢'] [MonoidalPreadditive 𝒢'] [MonoidalClosed 𝒢'] [BraidedCategory 𝒢']
  {𝒮' : Type u₆} [Category.{v₆} 𝒮'] [Abelian 𝒮'] [IsGrothendieckAbelian.{v₆} 𝒮']
  [MonoidalCategory 𝒮'] [MonoidalPreadditive 𝒮'] [MonoidalClosed 𝒮'] [BraidedCategory 𝒮']

local instance hasColimitsOfSize_projectionBaseChange_𝒜 : HasColimitsOfSize.{0, 0} 𝒜 :=
  hasColimitsOfSizeShrink 𝒜

local instance hasColimitsOfSize_projectionBaseChange_𝒢 : HasColimitsOfSize.{0, 0} 𝒢 :=
  hasColimitsOfSizeShrink 𝒢

local instance hasColimitsOfSize_projectionBaseChange_𝒮 : HasColimitsOfSize.{0, 0} 𝒮 :=
  hasColimitsOfSizeShrink 𝒮

local instance hasColimitsOfSize_projectionBaseChange_𝒜' : HasColimitsOfSize.{0, 0} 𝒜' :=
  hasColimitsOfSizeShrink 𝒜'

local instance hasColimitsOfSize_projectionBaseChange_𝒢' : HasColimitsOfSize.{0, 0} 𝒢' :=
  hasColimitsOfSizeShrink 𝒢'

local instance hasColimitsOfSize_projectionBaseChange_𝒮' : HasColimitsOfSize.{0, 0} 𝒮' :=
  hasColimitsOfSizeShrink 𝒮'

variable {i : 𝒜 ⥤ 𝒮} {j : 𝒜 ⥤ 𝒢} {r : 𝒢 ⥤ 𝒜} [i.Additive] [j.Additive] [r.Additive]
  (adj : j ⊣ r)
  {i' : 𝒜' ⥤ 𝒮'} {j' : 𝒜' ⥤ 𝒢'} {r' : 𝒢' ⥤ 𝒜'} [i'.Additive] [j'.Additive] [r'.Additive]
  (adj' : j' ⊣ r')
  {t : 𝒜 ⥤ 𝒜'} {s : 𝒮 ⥤ 𝒮'} {g : 𝒢 ⥤ 𝒢'} [t.Additive] [s.Additive] [g.Additive]
  (a : i ⋙ s ⟶ t ⋙ i') (c : t ⋙ j' ≅ j ⋙ g)
  [(i.mapHomologicalComplex (ComplexShape.up ℤ)).LaxMonoidal]
  [(j.mapHomologicalComplex (ComplexShape.up ℤ)).Monoidal]
  [(i'.mapHomologicalComplex (ComplexShape.up ℤ)).LaxMonoidal]
  [(j'.mapHomologicalComplex (ComplexShape.up ℤ)).Monoidal]
  [(t.mapHomologicalComplex (ComplexShape.up ℤ)).LaxMonoidal]
  [(s.mapHomologicalComplex (ComplexShape.up ℤ)).LaxMonoidal]
  [(g.mapHomologicalComplex (ComplexShape.up ℤ)).LaxMonoidal]

/-- **Base change of the chain-level tensor comparison of a whiskered unit.** On complexes,
the comparison `unitChainB` of `j ⊣ r`, transported along `s`, followed by the exchange
`unitExchangeSnd` of the targets, equals the exchange tensored with `a`, followed by the
comparison `unitChainB` of `j' ⊣ r'` and the tensorator of `t`. The hypotheses say that `a` and
the inverse of `c` are compatible with the tensorators on complexes. -/
theorem unitChainB_unitExchangeSnd
    (ha : ∀ X Y : CochainComplex 𝒜 ℤ,
      Functor.LaxMonoidal.μ (s.mapHomologicalComplex (ComplexShape.up ℤ))
          ((i.mapHomologicalComplex (ComplexShape.up ℤ)).obj X)
          ((i.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y) ≫
        (s.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (Functor.LaxMonoidal.μ (i.mapHomologicalComplex (ComplexShape.up ℤ)) X Y) ≫
        (NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)).app (X ⊗ Y) =
      ((NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)).app X ⊗ₘ
          (NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)).app Y) ≫
        Functor.LaxMonoidal.μ (i'.mapHomologicalComplex (ComplexShape.up ℤ))
          ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj X)
          ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y) ≫
        (i'.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (Functor.LaxMonoidal.μ (t.mapHomologicalComplex (ComplexShape.up ℤ)) X Y))
    (hc : ∀ X Y : CochainComplex 𝒜 ℤ,
      Functor.LaxMonoidal.μ (g.mapHomologicalComplex (ComplexShape.up ℤ))
          ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj X)
          ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y) ≫
        (g.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (Functor.LaxMonoidal.μ (j.mapHomologicalComplex (ComplexShape.up ℤ)) X Y) ≫
        (NatTrans.mapHomologicalComplex c.inv (ComplexShape.up ℤ)).app (X ⊗ Y) =
      ((NatTrans.mapHomologicalComplex c.inv (ComplexShape.up ℤ)).app X ⊗ₘ
          (NatTrans.mapHomologicalComplex c.inv (ComplexShape.up ℤ)).app Y) ≫
        Functor.LaxMonoidal.μ (j'.mapHomologicalComplex (ComplexShape.up ℤ))
          ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj X)
          ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y) ≫
        (j'.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (Functor.LaxMonoidal.μ (t.mapHomologicalComplex (ComplexShape.up ℤ)) X Y))
    (K P : CochainComplex 𝒜 ℤ) :
    Functor.LaxMonoidal.μ (s.mapHomologicalComplex (ComplexShape.up ℤ))
        ((((j ⋙ r) ⋙ i).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
        ((i.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
      (s.mapHomologicalComplex (ComplexShape.up ℤ)).map (unitChainB adj K P) ≫
      (NatTrans.mapHomologicalComplex (DerivedCone.unitExchangeSnd adj adj' a c)
        (ComplexShape.up ℤ)).app (K ⊗ P) =
    ((NatTrans.mapHomologicalComplex (DerivedCone.unitExchangeSnd adj adj' a c)
          (ComplexShape.up ℤ)).app K ⊗ₘ
        (NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)).app P) ≫
      unitChainB adj' ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
        ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
      (((j' ⋙ r') ⋙ i').mapHomologicalComplex (ComplexShape.up ℤ)).map
        (Functor.LaxMonoidal.μ (t.mapHomologicalComplex (ComplexShape.up ℤ)) K P) := by
  let aH : i.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ s.mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      t.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ i'.mapHomologicalComplex (ComplexShape.up ℤ) :=
    { app := fun X => (NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)).app X
      naturality := fun _ _ f => (NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)).naturality f }
  let cH : t.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ j'.mapHomologicalComplex (ComplexShape.up ℤ) ≅
      j.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ g.mapHomologicalComplex (ComplexShape.up ℤ) :=
    NatIso.ofComponents (fun X => (NatIso.mapHomologicalComplex c (ComplexShape.up ℤ)).app X)
      (fun f => (NatTrans.mapHomologicalComplex c.hom (ComplexShape.up ℤ)).naturality f)
  let mH : r.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ t.mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      g.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ r'.mapHomologicalComplex (ComplexShape.up ℤ) :=
    { app := fun X => (NatTrans.mapHomologicalComplex (mateEquiv adj adj' c.hom)
          (ComplexShape.up ℤ)).app X
      naturality := fun _ _ f => (NatTrans.mapHomologicalComplex (mateEquiv adj adj' c.hom)
          (ComplexShape.up ℤ)).naturality f }
  have hm : ∀ A : CochainComplex 𝒢 ℤ, (j'.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (mH.app A) ≫ (adj'.mapHomologicalComplex (ComplexShape.up ℤ)).counit.app
          ((g.mapHomologicalComplex (ComplexShape.up ℤ)).obj A) =
      cH.hom.app ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj A) ≫
        (g.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).counit.app A) := by
    intro A
    ext n
    exact mateEquiv_counit adj adj' c.hom (A.X n)
  exact projectionChain_baseChange (adj.mapHomologicalComplex (ComplexShape.up ℤ))
    (adj'.mapHomologicalComplex (ComplexShape.up ℤ)) aH cH mH ha hc hm K P

end Chain

end Langlands.DerivedTensorCone
