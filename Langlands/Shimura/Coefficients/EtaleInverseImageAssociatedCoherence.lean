import Langlands.Shimura.Coefficients.EtaleInverseImageVaryingSystem
import Langlands.Shimura.Coefficients.EtaleAssociatedTransport

/-! # Composition of inverse images of constant associated sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Geometry.EtaleInverseImage

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.Coefficients

variable {X Z : Scheme.{u}} (f : Z ⟶ X) (R : Type u) [CommRing R]
  {G : Type u} [Group G] (Y : Action X.Etale G) (M : Action (ModuleCat.{u} R) G)

set_option hygiene false in
local notation "Mod" => ModuleCat.{u} R
set_option hygiene false in
local notation "I(" f ")" => inverseImage f R
set_option hygiene false in
local notation "B(" f "," Y ")" => (etaleTorsorPullbackFunctor f G).obj Y
set_option hygiene false in
local notation "A(" T "," Y ")" => (etaleAssociatedFunctor T Y).obj M
set_option hygiene false in
local notation "C(" T ")" => (constantSheaf (Scheme.smallEtaleTopology T) Mod).obj M.V
set_option hygiene false in
local notation "inc(" T "," Y ")" => etaleAssociatedInclusion T Y M
set_option hygiene false in
local notation "cm(" f ")" => (inverseImageConstantIso f R).hom.app M.V
set_option hygiene false in
local notation "am(" f "," Y ")" => (inverseImageConstantAssociatedMap f R Y).app M

/-- The inverse image comparison for associated coefficients agrees with the
restriction comparison along an étale morphism. -/
@[reassoc]
theorem inverseImageConstantAssociatedMap_etale [Etale f] :
    am(f,Y) = (inverseImageIsoRestriction f R).hom.app A(X,Y) ≫
      (etaleConstantAssociatedPullback f R Y).hom.app M := by
  let e := inverseImageIsoRestriction f R
  apply (cancel_mono (inc(Z,B(f,Y)))).mp
  change am(f,Y) ≫ inc(Z,B(f,Y)) =
    (e.hom.app A(X,Y) ≫ (etaleConstantAssociatedPullback f R Y).hom.app M) ≫ inc(Z,B(f,Y))
  rw [Category.assoc]
  erw [inverseImageConstantAssociatedMap_inclusion f R Y M,
    etaleConstantAssociatedPullback_hom_inclusion f R Y M]
  rw [inverseImageProductSheafMap_etale]
  simp only [Category.assoc]
  erw [← e.hom.naturality_assoc (inc(X,Y))]
  rw [← Functor.map_comp, ← inverseImageConstantIso_etale, Iso.inv_hom_id_app_assoc]
  rfl

variable {W : Scheme.{u}} (g : W ⟶ Z)

set_option hygiene false in
local notation "c" => (etaleTorsorPullbackComp f G g).hom.app Y
set_option hygiene false in
local notation "fY" => B(f,Y)
set_option hygiene false in
local notation "gfY" => B(g ≫ f,Y)
set_option hygiene false in
local notation "g_fY" => B(g,fY)

/-- Successive inverse images give the associated-sheaf comparison for the
composite after the canonical change of cover. -/
@[reassoc]
theorem inverseImageConstantAssociatedMap_comp :
    (inverseImageComp R f g).hom.app A(X,Y) ≫ am(g ≫ f,Y) =
      (I(g)).map am(f,Y) ≫ am(g,fY) ≫
        etaleCrossCoverMap W (Y := g_fY) (Z := gfY) (MonoidHom.id G) c (𝟙 M) := by
  let d := etaleCrossCoverMap W (Y := g_fY) (Z := gfY) (MonoidHom.id G) c (𝟙 M)
  let e := inverseImageComp R f g
  apply (cancel_mono (inc(W,gfY))).mp
  change (e.hom.app A(X,Y) ≫ am(g ≫ f,Y)) ≫ inc(W,gfY) =
    ((I(g)).map am(f,Y) ≫ am(g,fY) ≫ d) ≫ inc(W,gfY)
  rw [Category.assoc, Category.assoc, Category.assoc]
  erw [etaleCrossCoverMap_id_inclusion_self (Y := g_fY) (Y' := gfY) c (c).hom rfl M,
    inverseImageConstantAssociatedMap_inclusion (g ≫ f) R Y M,
    inverseImageConstantAssociatedMap_inclusion_assoc g R fY M]
  change e.hom.app A(X,Y) ≫ (I(g ≫ f)).map inc(X,Y) ≫ _ = _
  rw [← e.hom.naturality_assoc (inc(X,Y))]
  rw [← Category.assoc (e.hom.app _) (inverseImageProductSheafMap _ _ _ _),
    inverseImageProductSheafMap_comp]
  simp only [Category.assoc]
  let P := productSheaf (R := R) W.smallEtaleTopology ((etaleObjectPullback (g ≫ f)).obj Y.V)
  erw [← P.map_comp, inverseImageConstantIso_comp f R g M.V]
  have he : (c).hom = (etaleObjectPullbackComp f g).hom.app Y.V := rfl
  rw [← he]
  erw [coverPullback_natural W.smallEtaleTopology (c).hom
    ((I(g)).map cm(f) ≫ cm(g))]
  rw [Functor.map_comp]
  simp only [Category.assoc]
  erw [← inverseImageProductSheafMap_natural_assoc g R ((etaleObjectPullback f).obj Y.V) cm(f)]
  erw [← (I(g)).map_comp_assoc am(f,Y) inc(Z,fY),
    inverseImageConstantAssociatedMap_inclusion f R Y M]
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc]
  rfl

section CoverIso

variable {T : Scheme.{u}} {Y₁ Y₂ Y₃ : Action T.Etale G}

/-- Changing the trivializing cover by an equivariant isomorphism gives the
contravariant isomorphism of associated coefficient sheaves. -/
def etaleAssociatedCoverIso (a : Y₂ ≅ Y₁) :
    A(T,Y₁) ≅ A(T,Y₂) where
  hom := etaleCrossCoverMap T (Y := Y₁) (Z := Y₂) (MonoidHom.id G) a.hom (𝟙 M)
  inv := etaleCrossCoverMap T (Y := Y₂) (Z := Y₁) (MonoidHom.id G) a.inv (𝟙 M)
  hom_inv_id := by
    rw [etaleCrossCoverMap_comp]
    change etaleCrossCoverMap T (Y := Y₁) (Z := Y₁) (MonoidHom.id G)
      (a.inv ≫ a.hom) (𝟙 M ≫ 𝟙 M) = _
    erw [a.inv_hom_id, Category.id_comp, etaleCrossCoverMap_id]
  inv_hom_id := by
    rw [etaleCrossCoverMap_comp]
    change etaleCrossCoverMap T (Y := Y₂) (Z := Y₂) (MonoidHom.id G)
      (a.hom ≫ a.inv) (𝟙 M ≫ 𝟙 M) = _
    erw [a.hom_inv_id, Category.id_comp, etaleCrossCoverMap_id]

/-- Successive cover identifications induce the reversed composition
on the associated sheaves. -/
@[reassoc]
theorem etaleAssociatedCoverIso_hom_comp (a : Y₂ ≅ Y₁) (b : Y₃ ≅ Y₂) :
    (etaleAssociatedCoverIso R M a).hom ≫ (etaleAssociatedCoverIso R M b).hom =
      (etaleAssociatedCoverIso R M (b ≪≫ a)).hom := by
  change etaleCrossCoverMap T (Y := Y₁) (Z := Y₂) (MonoidHom.id G) a.hom (𝟙 M) ≫
    etaleCrossCoverMap T (Y := Y₂) (Z := Y₃) (MonoidHom.id G) b.hom (𝟙 M) = _
  rw [etaleCrossCoverMap_comp]
  change etaleCrossCoverMap T (Y := Y₁) (Z := Y₃) (MonoidHom.id G)
    (b.hom ≫ a.hom) (𝟙 M ≫ 𝟙 M) =
    etaleCrossCoverMap T (Y := Y₁) (Z := Y₃) (MonoidHom.id G) (b.hom ≫ a.hom) (𝟙 M)
  erw [Category.id_comp]

end CoverIso

/-- Identifying two equal base maps identifies the associated comparison
via the induced isomorphism of pulled-back covers. -/
theorem inverseImageConstantAssociatedMap_congr {f f' : Z ⟶ X} (h : f = f') :
    (inverseImageCongr R h).hom.app A(X,Y) ≫ am(f',Y) =
      am(f,Y) ≫ (etaleAssociatedCoverIso R M
        (eqToIso (congrArg (fun k : Z ⟶ X => B(k,Y)) h)).symm).hom := by
  subst f'
  simp [etaleAssociatedCoverIso, inverseImageCongr_refl]
  exact (Category.comp_id _).symm

end Langlands.Shimura.Coefficients
