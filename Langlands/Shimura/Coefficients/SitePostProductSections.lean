import Langlands.Shimura.Coefficients.SiteConstantUnitSquare
import Langlands.Shimura.Coefficients.CrossCover

/-! # Product section sheaves under postcomposition of charts -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.Coefficients

variable {D D' : Type (u + 1)} [Category.{u} D] [Category.{u} D']
  [HasBinaryProducts D] [HasBinaryProducts D']
  {S : GrothendieckTopology D} {S' : GrothendieckTopology D'}
  (P : D' ⥤ D) [P.IsContinuous S' S] (R : Type u) [CommRing R]
  {B : D'} {V : D} (a : P.obj B ⟶ V)

/-- The product map obtained by postcomposing the chart and its lift to a cover. -/
def sitePostProductHom (W : D') : P.obj (B ⨯ W) ⟶ V ⨯ P.obj W :=
  prod.lift (P.map prod.fst ≫ a) (P.map prod.snd)

/-- Postcomposition of charts and a map of covers induce restriction of product sections. -/
def sitePostProductSheafMap (F : Sheaf S (ModuleCat.{u} R)) :
    (P.sheafPushforwardContinuous (ModuleCat.{u} R) S' S).obj ((productSheaf S V).obj F) ⟶
      (productSheaf S' B).obj ((P.sheafPushforwardContinuous (ModuleCat.{u} R) S' S).obj F) where
  hom.app W := F.obj.map (sitePostProductHom P a W.unop).op
  hom.naturality {W W'} b := by
    change F.obj.map (prod.map (𝟙 V) (P.map b.unop)).op ≫
        F.obj.map (sitePostProductHom P a W'.unop).op =
      F.obj.map (sitePostProductHom P a W.unop).op ≫
        F.obj.map (P.map (prod.map (𝟙 B) b.unop)).op
    rw [← F.obj.map_comp, ← F.obj.map_comp, ← op_comp, ← op_comp]
    congr 2
    apply prod.hom_ext
    · simp [sitePostProductHom, ← Functor.map_comp_assoc]
    · simp [sitePostProductHom, ← Functor.map_comp_assoc, ← Functor.map_comp]

section Square

variable {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C']
  [HasBinaryProducts C] [HasBinaryProducts C']
  {E : C' ⥤ C} {F : C ⥤ D} {G : C' ⥤ D'}
  (θ : E ⋙ F ≅ G ⋙ P) {U : C'} {V₀ : C} (b : E.obj U ⟶ V₀)

/-- In a square of site functors the postcomposition product maps commute
with the two product comparisons and the isomorphism of composites. -/
theorem sitePostProductHom_square (W : C') :
    F.map (sitePostProductHom E b W) ≫ prodComparison F V₀ (E.obj W) =
      θ.hom.app (U ⨯ W) ≫ P.map (prodComparison G U W) ≫
        sitePostProductHom P (θ.inv.app U ≫ F.map b) (G.obj W) ≫
          prod.map (𝟙 (F.obj V₀)) (θ.inv.app W) := by
  have hl := θ.hom.naturality (prod.fst : U ⨯ W ⟶ U)
  have hr := θ.hom.naturality (prod.snd : U ⨯ W ⟶ W)
  change F.map (E.map (prod.fst : U ⨯ W ⟶ U)) ≫ θ.hom.app U =
    θ.hom.app (U ⨯ W) ≫ P.map (G.map (prod.fst : U ⨯ W ⟶ U)) at hl
  change F.map (E.map (prod.snd : U ⨯ W ⟶ W)) ≫ θ.hom.app W =
    θ.hom.app (U ⨯ W) ≫ P.map (G.map (prod.snd : U ⨯ W ⟶ W)) at hr
  have hfst : prod.map (𝟙 (F.obj V₀)) (θ.inv.app W) ≫ prod.fst = prod.fst := by
    rw [prod.map_fst, Category.comp_id]
  apply prod.hom_ext
  · simp only [Category.assoc, prodComparison_fst, sitePostProductHom]
    erw [hfst, prod.lift_fst, ← F.map_comp, prod.lift_fst, F.map_comp,
      ← P.map_comp_assoc, prodComparison_fst, ← reassoc_of% hl]
    rw [Iso.hom_inv_id_app_assoc]
  · simp only [Category.assoc, prodComparison_snd, prod.map_snd, sitePostProductHom,
      prod.lift_snd_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp]
    rw [prod.lift_snd, ← reassoc_of% hr, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm

end Square

end Langlands.Shimura.Coefficients
