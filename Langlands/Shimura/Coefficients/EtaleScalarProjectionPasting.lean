import Langlands.Geometry.EtaleInverseImageScalarSquare
import Langlands.Shimura.Coefficients.EtaleInverseImageFrameScalars

/-! # Pasting inverse images of scalar projections -/

noncomputable section

namespace Langlands.Shimura.Coefficients

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Functor
open Langlands.Geometry.EtaleCohomologyAction Langlands.Geometry.EtaleDerivedSections
open Langlands.Geometry.EtaleInverseImage

universe u

set_option autoImplicit false
set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
variable {X Y X' Y' : Scheme.{u}}

local notation "E[" Z "]" => sheafExtendScalars φ Z
local notation "I[" f "]" => inverseImage f R
local notation "J[" f "]" => inverseImage f S
local notation "e[" f "]" => inverseImageExtendScalarsIso φ f
local notation "P[" f "]" => inverseImageScalarProjection φ f

variable {F F' : ModuleSheaf X R} {B B' : ModuleSheaf X S}
variable (f : Y ⟶ X) (q : E[X].obj F ⟶ B)

/-- Inverse image of a scalar projection is natural in its source before
extension. -/
@[reassoc]
theorem inverseImageScalarProjection_precomp (a : F' ⟶ F) :
    P[f] (E[X].map a ≫ q) = E[Y].map (I[f].map a) ≫ P[f] q := by
  have h := e[f].inv.naturality a
  change E[Y].map (I[f].map a) ≫ e[f].inv.app F =
    e[f].inv.app F' ≫ J[f].map (E[X].map a) at h
  simp only [inverseImageScalarProjection, Functor.map_comp, ← Category.assoc, ← h]

/-- Inverse image of a scalar projection respects postcomposition. -/
@[reassoc]
theorem inverseImageScalarProjection_postcomp (b : B ⟶ B') :
    P[f] (q ≫ b) = P[f] q ≫ J[f].map b := by
  simp only [inverseImageScalarProjection, Functor.map_comp, Category.assoc]

/-- The scalar projection between successive inverse images, with tensor
extension taken on the final source. -/
def inverseImageScalarProjectionTwoStep (g : Y' ⟶ Y) (p : E[X].obj F ⟶ B) :
    E[Y'].obj (I[g].obj (I[f].obj F)) ⟶ J[g].obj (J[f].obj B) :=
  P[g] (P[f] p)

local notation "P₂[" f "," j "]" => inverseImageScalarProjectionTwoStep φ f j

private theorem scalarProjection_pasting {f₁ : Y' ⟶ Y} {i : X' ⟶ X} {g : Y' ⟶ X'}
    {a : I[f₁].obj (I[f].obj F) ⟶ I[g].obj (I[i].obj F)}
    {b : J[f₁].obj (J[f].obj (E[X].obj F)) ⟶ J[g].obj (J[i].obj (E[X].obj F))}
    {c : J[f₁].obj (J[f].obj B) ⟶ J[g].obj (J[i].obj B)}
    (h : J[f₁].map (e[f].hom.app F) ≫ e[f₁].hom.app (I[f].obj F) ≫ E[Y'].map a =
      b ≫ J[g].map (e[i].hom.app F) ≫ e[g].hom.app (I[i].obj F))
    (hn : J[f₁].map (J[f].map q) ≫ c = b ≫ J[g].map (J[i].map q)) :
    P₂[f,f₁] q ≫ c = E[Y'].map a ≫ P₂[i,g] q := by
  let l := J[f₁].mapIso (e[f].app F) ≪≫ e[f₁].app (I[f].obj F)
  let r := J[g].mapIso (e[i].app F) ≪≫ e[g].app (I[i].obj F)
  change l.hom ≫ E[Y'].map a = b ≫ r.hom at h
  apply (cancel_epi l.hom).1
  simpa only [inverseImageScalarProjectionTwoStep, inverseImageScalarProjection,
    Functor.map_comp, Category.assoc,
    l, r, Iso.trans_inv, Functor.mapIso_inv, Iso.app_inv] using
    (show l.hom ≫ l.inv ≫ J[f₁].map (J[f].map q) ≫ c =
        (l.hom ≫ E[Y'].map a) ≫ r.inv ≫ J[g].map (J[i].map q) by
      rw [Iso.hom_inv_id_assoc, h]
      simpa only [Category.assoc, Iso.hom_inv_id_assoc] using hn)

/-- The two iterated scalar projections are identified by the inverse image
comparisons of a commuting square. -/
@[reassoc]
theorem inverseImageScalarProjection_square (i : X' ⟶ X) (j : Y' ⟶ Y) (g : Y' ⟶ X')
    (h : j ≫ f = g ≫ i) :
    P₂[f,j] q ≫ (inverseImageSquare S f i j g h).hom.app B =
      E[Y'].map ((inverseImageSquare R f i j g h).hom.app F) ≫ P₂[i,g] q :=
  scalarProjection_pasting φ f q (inverseImageExtendScalarsIso_square φ f i j g h F)
    ((inverseImageSquare S f i j g h).hom.naturality q)

/-- Two successive scalar projections agree with the projection along the
composite after the inverse image comparisons on source and target. -/
@[reassoc]
theorem inverseImageScalarProjection_comp (g : Y' ⟶ Y) :
    P₂[f,g] q ≫ (inverseImageComp S f g).hom.app B =
      E[Y'].map ((inverseImageComp R f g).hom.app F) ≫ P[g ≫ f] q := by
  let l := J[g].mapIso (e[f].app F) ≪≫ e[g].app (I[f].obj F)
  let r := e[g ≫ f].app F
  have h : l.hom ≫ E[Y'].map ((inverseImageComp R f g).hom.app F) =
      (inverseImageComp S f g).hom.app (E[X].obj F) ≫ r.hom := by
    have h := congrArg (fun t => t.app F) (inverseImageExtendScalarsIso_comp φ f g)
    simpa only [l, r, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
      NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, associator_hom_app,
      associator_inv_app, Category.id_comp, Category.assoc] using h
  have hn := (inverseImageComp S f g).hom.naturality q
  change J[g].map (J[f].map q) ≫ (inverseImageComp S f g).hom.app B =
    (inverseImageComp S f g).hom.app (E[X].obj F) ≫ J[g ≫ f].map q at hn
  apply (cancel_epi l.hom).1
  simpa only [inverseImageScalarProjectionTwoStep, inverseImageScalarProjection,
    Functor.map_comp, Category.assoc,
    l, r, Iso.trans_inv, Functor.mapIso_inv, Iso.app_inv] using
    (show l.hom ≫ l.inv ≫ J[g].map (J[f].map q) ≫ (inverseImageComp S f g).hom.app B =
        (l.hom ≫ E[Y'].map ((inverseImageComp R f g).hom.app F)) ≫ r.inv ≫
          J[g ≫ f].map q by
      rw [Iso.hom_inv_id_assoc, h]
      simpa only [Category.assoc, Iso.hom_inv_id_assoc] using hn)

end Langlands.Shimura.Coefficients
