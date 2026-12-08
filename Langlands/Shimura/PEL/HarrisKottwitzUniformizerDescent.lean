import Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
import Langlands.Shimura.PEL.HarrisKottwitzUniformizerStageMaps

/-! # The uniformizer correspondence on a geometric fibre -/

noncomputable section

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Functor Opposite
open Langlands.Geometry EtaleCohomologyAction EtaleDerivedSections EtaleInverseImage
  EtaleFrobeniusCorrespondenceLefschetz
open Langlands.Global AdelicFunctoriality Langlands.Shimura.Coefficients

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000

variable {K : Type} [Field K] [NumberField K] {p : FinitePlace ℚ}
variable (l : FinitePlacesAbove K p) {X Y : Scheme.{0}}
variable (π : CoefficientIntegers l.1)
variable {L M N : ℕᵒᵖ ⥤ ModuleSheaf X (HarrisCoefficientIntegers K p)}

local notation "A" => HarrisCoefficientIntegers K p
local notation "O" => CoefficientIntegers l.1
local notation "ev" => Pi.evalRingHom (fun j : FinitePlacesAbove K p => CoefficientIntegers j.1) l
local notation "E[" Z "]" => sheafExtendScalars ev Z
local notation "I[" f "]" => inverseImage f A
local notation "J[" f "]" => inverseImage f O
local notation "U[" L "]" => cmHarrisUniformizerReduction l π L
local notation "e[" f "," L "]" => cmHarrisUniformizerInverseImageIso l f π L
local notation "Umap" => cmHarrisUniformizerMap l π
local notation "pos[" i "]" => op ((i).unop + 1)

private theorem uniformizerMap_comp_app (α : L ⟶ M) (β : M ⟶ N) (n : ℕᵒᵖ) :
    (Umap (α ≫ β)).app n = (Umap α).app n ≫ (Umap β).app n := by
  apply (cancel_epi (cmHarrisUniformizerProjection l π L n)).mp
  rw [projection_cmHarrisUniformizerMap, projection_cmHarrisUniformizerMap_assoc,
    projection_cmHarrisUniformizerMap, NatTrans.comp_app, E[X].map_comp, Category.assoc]

private theorem uniformizerMap_id_app (L : ℕᵒᵖ ⥤ ModuleSheaf X A) (n : ℕᵒᵖ) :
    (Umap (𝟙 L)).app n = 𝟙 (U[L].obj n) := by
  apply (cancel_epi (cmHarrisUniformizerProjection l π L n)).mp
  rw [projection_cmHarrisUniformizerMap, NatTrans.id_app, E[X].map_id,
    Category.id_comp, Category.comp_id]

@[reassoc]
private theorem uniformizerMap_inv_hom_app (e : L ≅ M) (n : ℕᵒᵖ) :
    (Umap e.inv).app n ≫ (Umap e.hom).app n = 𝟙 (U[M].obj n) := by
  rw [← uniformizerMap_comp_app, Iso.inv_hom_id, uniformizerMap_id_app]

@[reassoc]
private theorem uniformizerMap_hom_inv_app (e : L ≅ M) (n : ℕᵒᵖ) :
    (Umap e.hom).app n ≫ (Umap e.inv).app n = 𝟙 (U[L].obj n) := by
  rw [← uniformizerMap_comp_app, Iso.hom_inv_id, uniformizerMap_id_app]

@[reassoc]
private theorem uniformizerInverseImageIso_naturality (f : Y ⟶ X) (α : L ⟶ M) (n : ℕᵒᵖ) :
    J[f].map ((Umap α).app n) ≫ (e[f, M]).hom.app n =
      (e[f, L]).hom.app n ≫ (Umap (Functor.whiskerRight α I[f])).app n := by
  let q := cmHarrisUniformizerProjection l π L n
  have : Epi (J[f].map q) := (J[f]).map_epi _
  apply (cancel_epi (J[f].map q)).mp
  rw [← J[f].map_comp_assoc, projection_cmHarrisUniformizerMap, J[f].map_comp,
    Category.assoc, projection_uniformizerInverseImageIso, projection_uniformizerInverseImageIso_assoc,
    projection_cmHarrisUniformizerMap, Functor.whiskerRight_app]
  have hn := (inverseImageExtendScalarsIso ev f).hom.naturality (α.app pos[n])
  simp only [Functor.comp_map] at hn
  exact (reassoc_of% hn) _

private theorem uniformizerSquare_inv_app {X' Y' : Scheme.{0}}
    (f : Y ⟶ X) (i : X' ⟶ X) (j : Y' ⟶ Y) (g : Y' ⟶ X')
    (h : j ≫ f = g ≫ i) (L : ℕᵒᵖ ⥤ ModuleSheaf X A) (n : ℕᵒᵖ) :
    (e[g, L ⋙ I[i]]).hom.app n ≫
        (Umap (Functor.whiskerLeft L (inverseImageSquare A f i j g h).inv)).app n ≫
        (e[j, L ⋙ I[f]]).inv.app n =
      J[g].map ((e[i, L]).inv.app n) ≫
        (inverseImageSquare O f i j g h).inv.app (U[L].obj n) ≫
        J[j].map ((e[f, L]).hom.app n) := by
  let sq := isoWhiskerLeft L (inverseImageSquare A f i j g h)
  apply (cancel_mono ((e[j, L ⋙ I[f]]).hom.app n)).mp
  simp only [Category.assoc, Iso.inv_hom_id_app]
  have hs := cmHarrisUniformizerInverseImageIso_square_assoc l π f i j g h L n
    ((Umap sq.inv).app n)
  change J[j].map ((e[f, L]).hom.app n) ≫ (e[j, L ⋙ I[f]]).hom.app n ≫
    (Umap sq.hom).app n ≫ (Umap sq.inv).app n = _ at hs
  have hl : (e[j, L ⋙ I[f]]).hom.app n ≫ 𝟙 (U[L ⋙ I[f] ⋙ I[j]].obj n) =
      (e[j, L ⋙ I[f]]).hom.app n := Category.comp_id _
  rw [uniformizerMap_hom_inv_app, hl] at hs
  have hr : (Umap (Functor.whiskerLeft L (inverseImageSquare A f i j g h).inv)).app n ≫
      𝟙 (U[(L ⋙ I[f]) ⋙ I[j]].obj n) =
      (Umap (Functor.whiskerLeft L (inverseImageSquare A f i j g h).inv)).app n :=
    Category.comp_id _
  rw [hr]
  rw [hs, Iso.inv_hom_id_app_assoc, ← J[g].map_comp_assoc, Iso.inv_hom_id_app,
    J[g].map_id, Category.id_comp]
  rfl

/-- The correspondence coefficient map on the reduced geometric system
agrees with pullback of the coefficient map on the reduced base system. -/
theorem cmHarrisUniformizerCorrespondenceCoefficient_geometric
    {C C' X' : Scheme.{0}} {c₁ c₂ : C ⟶ X} {pr : X' ⟶ X} {prC : C' ⟶ C}
    {c₁' c₂' : C' ⟶ X'} (h₁ : c₁' ≫ pr = prC ≫ c₁) (h₂ : c₂' ≫ pr = prC ≫ c₂)
    (v : L ⋙ I[c₂] ⟶ L ⋙ I[c₁]) (n : ℕᵒᵖ) :
    J[c₂'].map ((e[pr, L]).hom.app n) ≫
        (cmHarrisUniformizerCorrespondenceCoefficient l π c₁' c₂'
          (correspondenceCoefficient h₁ h₂ v)).app n =
      (correspondenceCoefficient h₁ h₂
        (cmHarrisUniformizerCorrespondenceCoefficient l π c₁ c₂ v)).app n ≫
        J[c₁'].map ((e[pr, L]).hom.app n) := by
  simp only [cmHarrisUniformizerCorrespondenceCoefficient, correspondenceCoefficient,
    uniformizerMap_comp_app, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
    Functor.map_comp, Category.assoc]
  rw [cmHarrisUniformizerInverseImageIso_square_assoc,
    ← uniformizerInverseImageIso_naturality_assoc,
    uniformizerSquare_inv_app]

@[reassoc]
private theorem scalarComparison_triangle {Z : Scheme.{0}} (f : Y ⟶ X) (g : Z ⟶ Y)
    {q : Z ⟶ X} (h : g ≫ f = q) (G : ModuleSheaf X A) :
    J[g].map ((inverseImageExtendScalarsIso ev f).hom.app G) ≫
        (inverseImageExtendScalarsIso ev g).hom.app (I[f].obj G) ≫
        E[Z].map ((projectionInverseImageIso A f q g h).hom.app G) =
      (projectionInverseImageIso O f q g h).hom.app (E[X].obj G) ≫
        (inverseImageExtendScalarsIso ev q).hom.app G := by
  subst q
  have hc := congrArg (fun t => t.app G) (inverseImageExtendScalarsIso_comp ev f g)
  simpa only [projectionInverseImageIso, inverseImageCongr_refl, Iso.refl_hom, Iso.trans_hom,
    NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, associator_hom_app, associator_inv_app,
    Category.id_comp, Category.comp_id] using hc

/-- Uniformizer reduction commutes with the canonical coefficient map of
a morphism over the base. -/
@[reassoc]
theorem cmHarrisUniformizerPullbackCoefficient_over (f : Y ⟶ X) (g : Y ⟶ Y)
    (h : g ≫ f = f) (L : ℕᵒᵖ ⥤ ModuleSheaf X A) (n : ℕᵒᵖ) :
    J[g].map ((e[f, L]).hom.app n) ≫
        (cmHarrisUniformizerPullbackCoefficient l g π
          ((Functor.associator L I[f] I[g]).hom ≫
            Functor.whiskerLeft L (projectionInverseImageIso A f f g h).hom)).app n =
      (projectionInverseImageIso O f f g h).hom.app (U[L].obj n) ≫ (e[f, L]).hom.app n := by
  let q := cmHarrisUniformizerProjection l π L n
  have : Epi (J[g].map (J[f].map q)) := (J[g]).map_epi _
  apply (cancel_epi (J[g].map (J[f].map q))).mp
  have hn := (projectionInverseImageIso O f f g h).hom.naturality q
  simp only [Functor.comp_map] at hn
  simp only [cmHarrisUniformizerPullbackCoefficient, NatTrans.comp_app]
  rw [reassoc_of% hn, ← J[g].map_comp_assoc, projection_uniformizerInverseImageIso,
    J[g].map_comp, Category.assoc, projection_uniformizerInverseImageIso_assoc,
    projection_cmHarrisUniformizerMap]
  simp only [NatTrans.comp_app, associator_hom_app, whiskerLeft_app, Category.id_comp]
  exact scalarComparison_triangle_assoc l f g h (L.obj pos[n]) _

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
