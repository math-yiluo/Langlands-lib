import Langlands.Shimura.Coefficients.EtaleScalarProjectionPasting

/-! # Restricting a weighted scalar projection square -/

noncomputable section

namespace Langlands.Shimura.Coefficients

open _root_.AlgebraicGeometry _root_.CategoryTheory
open Langlands.Geometry.EtaleDerivedSections Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtaleCohomologyAction

universe u

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
variable {X Y X' Y' : Scheme.{u}}
variable (i : X' ⟶ X) (j : Y' ⟶ Y)

local notation "E[" Z "]" => sheafExtendScalars φ Z
local notation "I[" f "]" => inverseImage f R
local notation "J[" f "]" => inverseImage f S
local notation "P[" f "]" => inverseImageScalarProjection φ f

variable {F : ModuleSheaf X R} {F' : ModuleSheaf X' R} {B : ModuleSheaf X S}
variable (e : I[i].obj F ≅ F') (q : E[X].obj F ⟶ B)

/-- Compare the two pullbacks of the source along a commuting square and apply
the coefficient comparison on the restricted base. -/
def scalarProjectionLegIso
    (f : Y ⟶ X) (g : Y' ⟶ X') (h : j ≫ f = g ≫ i) :
    I[j].obj (I[f].obj F) ≅ I[g].obj F' :=
  (inverseImageSquare R f i j g h).app F ≪≫ I[g].mapIso e

local notation "p" => E[X'].map e.inv ≫ P[i] q
local notation "R[" h "]" => scalarProjectionLegIso i j e _ _ h
local notation "S[" h "]" => (inverseImageSquare S _ i j _ h).app B

@[reassoc]
theorem scalarProjectionLegIso_projection
    (f : Y ⟶ X) (g : Y' ⟶ X') (h : j ≫ f = g ≫ i) :
    P[j] (P[f] q) ≫ S[h].hom = E[Y'].map R[h].hom ≫ P[g] p := by
  rw [inverseImageScalarProjection_precomp]
  simp only [scalarProjectionLegIso, Iso.app_hom, Iso.trans_hom, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc]
  rw [← E[Y'].map_comp_assoc (I[g].map e.hom) (I[g].map e.inv), ← I[g].map_comp,
    Iso.hom_inv_id, (I[g]).map_id, (E[Y']).map_id, Category.id_comp]
  exact inverseImageScalarProjection_square φ f q i j g h

variable {a b : Y ⟶ X} {a' b' : Y' ⟶ X'}
variable (ha : j ≫ a = a' ≫ i) (hb : j ≫ b = b' ≫ i)
variable (c : I[b].obj F ⟶ I[a].obj F) (d : J[b].obj B ⟶ J[a].obj B)
variable (c' : I[b'].obj F' ⟶ I[a'].obj F') (d' : J[b'].obj (J[i].obj B) ⟶ J[a'].obj (J[i].obj B))

set_option maxRecDepth 1024 in
/-- An injective restriction of maps detects the weighted scalar projection
square after the two leg comparisons. -/
theorem scalarProjection_intertwine_of_inverseImage
    (hinj : Function.Injective (J[j].map (X := E[Y].obj (I[b].obj F)) (Y := J[a].obj B)))
    (hc : I[j].map c = R[hb].hom ≫ c' ≫ R[ha].inv)
    (hd : J[j].map d ≫ S[ha].hom = S[hb].hom ≫ d')
    (m n : ℕ) (h : m • (E[Y'].map c' ≫ P[a'] p) = n • (P[b'] p ≫ d')) :
    m • (E[Y].map c ≫ P[a] q) = n • (P[b] q ≫ d) := by
  apply hinj
  let t := (inverseImageExtendScalarsIso φ j).inv.app (I[b].obj F)
  let C := R[ha]
  let D := R[hb]
  apply (cancel_epi t).1
  apply (cancel_mono S[ha].hom).1
  suffices hh : m • (P[j] (E[Y].map c ≫ P[a] q) ≫ S[ha].hom) =
      n • (P[j] (P[b] q ≫ d) ≫ S[ha].hom) by
    simpa only [Functor.map_nsmul, Preadditive.comp_nsmul, Preadditive.nsmul_comp, t,
      inverseImageScalarProjection, Functor.map_comp, Category.assoc] using hh
  rw [inverseImageScalarProjection_precomp, inverseImageScalarProjection_postcomp,
    Category.assoc, Category.assoc, hd,
    scalarProjectionLegIso_projection φ i j e q a a' ha,
    scalarProjectionLegIso_projection_assoc φ i j e q b b' hb]
  change m • (E[Y'].map (I[j].map c) ≫ E[Y'].map C.hom ≫ P[a'] p) =
    n • (E[Y'].map D.hom ≫ P[b'] p ≫ d')
  rw [hc, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [← E[Y'].map_comp_assoc C.inv C.hom, Iso.inv_hom_id, (E[Y']).map_id, Category.id_comp]
  simpa only [Preadditive.comp_nsmul, Category.assoc] using
    congrArg (fun x => E[Y'].map D.hom ≫ x) h

end Langlands.Shimura.Coefficients
