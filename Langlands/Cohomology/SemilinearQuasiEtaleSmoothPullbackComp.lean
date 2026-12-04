import Langlands.Cohomology.SemilinearQuasiEtaleSmoothPullback
import Langlands.Cohomology.ExactBaseChange.PullbackFunctoriality

/-!
# Identity and composition laws for pullback maps on smooth semilinear quasi-étale cohomology

For equivariant arrows `f : X ⟶ Y` and `g : Y ⟶ Z` of `SpaceOverField` satisfying
`QuasiEtaleTransfer`, this module compares the pullback maps `smoothCohomologyPullback` of
`SemilinearQuasiEtaleSmoothPullback` along `f ≫ g` and along `𝟙 X` with the composite of the
maps along `g` and `f` and with the identity.

* `QuasiEtaleTransfer.trans`, `QuasiEtaleTransfer.id`: the transfer hypothesis is stable under
  composition and holds for identities.
* `twistedQuasiEtalePostcomposeCompIso`, `twistedQuasiEtalePostcomposeIdIso`: twisted
  postcomposition with `f ≫ g` is postcomposition with `f` and then `g`, and postcomposition
  with `𝟙 X` is the identity, through isomorphisms with trivial twists and identity arrows.
* `sheafPullbackCompIso`, `gSheafPullbackCompIso`, `sheafPullbackIdIso`, `gSheafPullbackIdIso`:
  the induced isomorphisms of pullback functors on module sheaves and on smooth `G`-sheaves.
* `globalSectionsRepPullback_comp`, `smoothGlobalSectionsPullback_comp`,
  `exactGlobalSectionsPullback_comp` and their `_id` versions: restriction of global sections
  along the base arrows is compatible with these isomorphisms.
* `smoothCohomologyPullback_comp`, `smoothCohomologyPullback_id`: the composition and identity
  laws on smooth cohomology, deduced from `ExactBaseChange.exactPullbackNatTrans_comp`,
  `exactPullbackNatTrans_id` and `exactPullbackNatTrans_comp_whiskerRight`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Langlands.Analytic Langlands.Analytic.SpaceOverField
open Langlands.Sheaf.Equivariant Langlands.Sheaf.Equivariant.TwistedOver

universe u v z w uSite vSite wCoeff

set_option autoImplicit false

namespace Langlands.Analytic.SpaceOverField

/-- Quasi-étale transfer is stable under composition. -/
theorem QuasiEtaleTransfer.trans {X Y Z : SpaceOverField.{u, v}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : QuasiEtaleTransfer f) (hg : QuasiEtaleTransfer g) : QuasiEtaleTransfer (f ≫ g) where
  comp _ a ha := by
    rw [← Category.assoc]
    exact hg.comp _ (hf.comp a ha)
  cancel _ a ha := hf.cancel a (hg.cancel _ (by rwa [Category.assoc]))

/-- The identity satisfies quasi-étale transfer. -/
theorem QuasiEtaleTransfer.id (X : SpaceOverField.{u, v}) : QuasiEtaleTransfer (𝟙 X) where
  comp _ a ha := by rwa [Category.comp_id]
  cancel _ a ha := by rwa [Category.comp_id] at ha

variable {G : Type z} [Group G] {X Y Z : SpaceOverField.{u, v}} {f : X ⟶ Y} {g : Y ⟶ Z}
  (hf : QuasiEtaleTransfer f) (hg : QuasiEtaleTransfer g)
  (ρX : G →* Aut X) (ρY : G →* Aut Y) (ρZ : G →* Aut Z)
  (hρf : ∀ t : G, (ρX t).asIso.hom ≫ f = f ≫ (ρY t).asIso.hom)
  (hρg : ∀ t : G, (ρY t).asIso.hom ≫ g = g ≫ (ρZ t).asIso.hom)
  (hρfg : ∀ t : G, (ρX t).asIso.hom ≫ (f ≫ g) = (f ≫ g) ≫ (ρZ t).asIso.hom)

/-- Twisted postcomposition keeps the twist of an arrow. -/
theorem twistedQuasiEtalePostcompose_map_twist {ρX : G →* Aut X} {ρY : G →* Aut Y}
    {hρf : ∀ t : G, (ρX t).asIso.hom ≫ f = f ≫ (ρY t).asIso.hom}
    {U V : TwistedOver varyingFieldQuasiEtale ρX} (k : U ⟶ V) :
    Hom.twist ((twistedQuasiEtalePostcompose hf ρX ρY hρf).map k) = Hom.twist k := rfl

/-- Twisted postcomposition keeps the underlying arrow. -/
theorem twistedQuasiEtalePostcompose_map_left {ρX : G →* Aut X} {ρY : G →* Aut Y}
    {hρf : ∀ t : G, (ρX t).asIso.hom ≫ f = f ≫ (ρY t).asIso.hom}
    {U V : TwistedOver varyingFieldQuasiEtale ρX} (k : U ⟶ V) :
    Hom.left ((twistedQuasiEtalePostcompose hf ρX ρY hρf).map k) = Hom.left k := rfl

/-- The component at `U` of the reassociation from twisted postcomposition with `f ≫ g` to
twisted postcomposition with `f` and then `g`: trivial twist and identity arrow. -/
def twistedQuasiEtalePostcomposeCompHom (U : TwistedOver varyingFieldQuasiEtale ρX) :
    (twistedQuasiEtalePostcompose (hf.trans hg) ρX ρZ hρfg).obj U ⟶
      (twistedQuasiEtalePostcompose hg ρY ρZ hρg).obj
        ((twistedQuasiEtalePostcompose hf ρX ρY hρf).obj U) :=
  TwistedOver.homMk 1 (𝟙 U.obj.left) (by
    change 𝟙 _ ≫ (U.hom ≫ f) ≫ g = (U.hom ≫ f ≫ g) ≫ (ρZ 1).asIso.hom
    rw [rho_one_hom, Category.id_comp, Category.comp_id, Category.assoc])

/-- The inverse component of `twistedQuasiEtalePostcomposeCompHom`. -/
def twistedQuasiEtalePostcomposeCompInv (U : TwistedOver varyingFieldQuasiEtale ρX) :
    (twistedQuasiEtalePostcompose hg ρY ρZ hρg).obj
        ((twistedQuasiEtalePostcompose hf ρX ρY hρf).obj U) ⟶
      (twistedQuasiEtalePostcompose (hf.trans hg) ρX ρZ hρfg).obj U :=
  TwistedOver.homMk 1 (𝟙 U.obj.left) (by
    change 𝟙 _ ≫ U.hom ≫ f ≫ g = ((U.hom ≫ f) ≫ g) ≫ (ρZ 1).asIso.hom
    rw [rho_one_hom, Category.id_comp, Category.comp_id, Category.assoc])

@[simp]
theorem twistedQuasiEtalePostcomposeCompHom_twist (U : TwistedOver varyingFieldQuasiEtale ρX) :
    Hom.twist (twistedQuasiEtalePostcomposeCompHom hf hg ρX ρY ρZ hρf hρg hρfg U) = 1 := rfl

@[simp]
theorem twistedQuasiEtalePostcomposeCompHom_left (U : TwistedOver varyingFieldQuasiEtale ρX) :
    Hom.left (twistedQuasiEtalePostcomposeCompHom hf hg ρX ρY ρZ hρf hρg hρfg U) =
      𝟙 U.obj.left := rfl

@[simp]
theorem twistedQuasiEtalePostcomposeCompInv_twist (U : TwistedOver varyingFieldQuasiEtale ρX) :
    Hom.twist (twistedQuasiEtalePostcomposeCompInv hf hg ρX ρY ρZ hρf hρg hρfg U) = 1 := rfl

@[simp]
theorem twistedQuasiEtalePostcomposeCompInv_left (U : TwistedOver varyingFieldQuasiEtale ρX) :
    Hom.left (twistedQuasiEtalePostcomposeCompInv hf hg ρX ρY ρZ hρf hρg hρfg U) =
      𝟙 U.obj.left := rfl

/-- The component isomorphism of the reassociation. -/
def twistedQuasiEtalePostcomposeCompIsoApp (U : TwistedOver varyingFieldQuasiEtale ρX) :
    (twistedQuasiEtalePostcompose (hf.trans hg) ρX ρZ hρfg).obj U ≅
      (twistedQuasiEtalePostcompose hg ρY ρZ hρg).obj
        ((twistedQuasiEtalePostcompose hf ρX ρY hρf).obj U) where
  hom := twistedQuasiEtalePostcomposeCompHom hf hg ρX ρY ρZ hρf hρg hρfg U
  inv := twistedQuasiEtalePostcomposeCompInv hf hg ρX ρY ρZ hρf hρg hρfg U
  hom_inv_id := TwistedOver.hom_ext
    (by rw [comp_twist, twistedQuasiEtalePostcomposeCompInv_twist,
      twistedQuasiEtalePostcomposeCompHom_twist, mul_one, id_twist])
    (by
      rw [comp_left, twistedQuasiEtalePostcomposeCompInv_left,
        twistedQuasiEtalePostcomposeCompHom_left, id_left]
      exact Category.comp_id _)
  inv_hom_id := TwistedOver.hom_ext
    (by rw [comp_twist, twistedQuasiEtalePostcomposeCompInv_twist,
      twistedQuasiEtalePostcomposeCompHom_twist, mul_one, id_twist])
    (by
      rw [comp_left, twistedQuasiEtalePostcomposeCompInv_left,
        twistedQuasiEtalePostcomposeCompHom_left, id_left]
      exact Category.comp_id _)

/-- Naturality of the reassociation. -/
theorem twistedQuasiEtalePostcomposeCompHom_naturality
    {U V : TwistedOver varyingFieldQuasiEtale ρX} (k : U ⟶ V) :
    (twistedQuasiEtalePostcompose (hf.trans hg) ρX ρZ hρfg).map k ≫
        twistedQuasiEtalePostcomposeCompHom hf hg ρX ρY ρZ hρf hρg hρfg V =
      twistedQuasiEtalePostcomposeCompHom hf hg ρX ρY ρZ hρf hρg hρfg U ≫
        (twistedQuasiEtalePostcompose hg ρY ρZ hρg).map
          ((twistedQuasiEtalePostcompose hf ρX ρY hρf).map k) :=
  TwistedOver.hom_ext
    (by rw [comp_twist, comp_twist, twistedQuasiEtalePostcomposeCompHom_twist,
      twistedQuasiEtalePostcomposeCompHom_twist, twistedQuasiEtalePostcompose_map_twist,
      twistedQuasiEtalePostcompose_map_twist, twistedQuasiEtalePostcompose_map_twist,
      one_mul, mul_one])
    (by
      rw [comp_left, comp_left, twistedQuasiEtalePostcomposeCompHom_left,
        twistedQuasiEtalePostcomposeCompHom_left, twistedQuasiEtalePostcompose_map_left,
        twistedQuasiEtalePostcompose_map_left, twistedQuasiEtalePostcompose_map_left]
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Twisted postcomposition with `f ≫ g` is twisted postcomposition with `f` followed by
twisted postcomposition with `g`, with trivial twists and identity arrows as components. -/
def twistedQuasiEtalePostcomposeCompIso :
    twistedQuasiEtalePostcompose (hf.trans hg) ρX ρZ hρfg ≅
      twistedQuasiEtalePostcompose hf ρX ρY hρf ⋙ twistedQuasiEtalePostcompose hg ρY ρZ hρg :=
  NatIso.ofComponents (twistedQuasiEtalePostcomposeCompIsoApp hf hg ρX ρY ρZ hρf hρg hρfg)
    (twistedQuasiEtalePostcomposeCompHom_naturality hf hg ρX ρY ρZ hρf hρg hρfg)

section Identity

variable (hρid : ∀ t : G, (ρX t).asIso.hom ≫ 𝟙 X = 𝟙 X ≫ (ρX t).asIso.hom)

/-- The component at `U` of the unitor from twisted postcomposition with `𝟙 X` to the identity:
trivial twist and identity arrow. -/
def twistedQuasiEtalePostcomposeIdHom (U : TwistedOver varyingFieldQuasiEtale ρX) :
    (twistedQuasiEtalePostcompose (QuasiEtaleTransfer.id X) ρX ρX hρid).obj U ⟶ U :=
  TwistedOver.homMk 1 (𝟙 U.obj.left) (by
    change 𝟙 _ ≫ U.hom = (U.hom ≫ 𝟙 X) ≫ (ρX 1).asIso.hom
    rw [rho_one_hom, Category.id_comp, Category.comp_id, Category.comp_id])

/-- The inverse component of `twistedQuasiEtalePostcomposeIdHom`. -/
def twistedQuasiEtalePostcomposeIdInv (U : TwistedOver varyingFieldQuasiEtale ρX) :
    U ⟶ (twistedQuasiEtalePostcompose (QuasiEtaleTransfer.id X) ρX ρX hρid).obj U :=
  TwistedOver.homMk 1 (𝟙 U.obj.left) (by
    change 𝟙 _ ≫ U.hom ≫ 𝟙 X = U.hom ≫ (ρX 1).asIso.hom
    rw [rho_one_hom, Category.id_comp])

@[simp]
theorem twistedQuasiEtalePostcomposeIdHom_twist (U : TwistedOver varyingFieldQuasiEtale ρX) :
    Hom.twist (twistedQuasiEtalePostcomposeIdHom ρX hρid U) = 1 := rfl

@[simp]
theorem twistedQuasiEtalePostcomposeIdHom_left (U : TwistedOver varyingFieldQuasiEtale ρX) :
    Hom.left (twistedQuasiEtalePostcomposeIdHom ρX hρid U) = 𝟙 U.obj.left := rfl

@[simp]
theorem twistedQuasiEtalePostcomposeIdInv_twist (U : TwistedOver varyingFieldQuasiEtale ρX) :
    Hom.twist (twistedQuasiEtalePostcomposeIdInv ρX hρid U) = 1 := rfl

@[simp]
theorem twistedQuasiEtalePostcomposeIdInv_left (U : TwistedOver varyingFieldQuasiEtale ρX) :
    Hom.left (twistedQuasiEtalePostcomposeIdInv ρX hρid U) = 𝟙 U.obj.left := rfl

/-- The component isomorphism of the unitor. -/
def twistedQuasiEtalePostcomposeIdIsoApp (U : TwistedOver varyingFieldQuasiEtale ρX) :
    (twistedQuasiEtalePostcompose (QuasiEtaleTransfer.id X) ρX ρX hρid).obj U ≅ U where
  hom := twistedQuasiEtalePostcomposeIdHom ρX hρid U
  inv := twistedQuasiEtalePostcomposeIdInv ρX hρid U
  hom_inv_id := TwistedOver.hom_ext
    (by rw [comp_twist, twistedQuasiEtalePostcomposeIdInv_twist,
      twistedQuasiEtalePostcomposeIdHom_twist, mul_one, id_twist])
    (by
      rw [comp_left, twistedQuasiEtalePostcomposeIdInv_left,
        twistedQuasiEtalePostcomposeIdHom_left, id_left]
      exact Category.comp_id _)
  inv_hom_id := TwistedOver.hom_ext
    (by rw [comp_twist, twistedQuasiEtalePostcomposeIdInv_twist,
      twistedQuasiEtalePostcomposeIdHom_twist, mul_one, id_twist])
    (by
      rw [comp_left, twistedQuasiEtalePostcomposeIdInv_left,
        twistedQuasiEtalePostcomposeIdHom_left, id_left]
      exact Category.comp_id _)

/-- Naturality of the unitor. -/
theorem twistedQuasiEtalePostcomposeIdHom_naturality
    {U V : TwistedOver varyingFieldQuasiEtale ρX} (k : U ⟶ V) :
    (twistedQuasiEtalePostcompose (QuasiEtaleTransfer.id X) ρX ρX hρid).map k ≫
        twistedQuasiEtalePostcomposeIdHom ρX hρid V =
      twistedQuasiEtalePostcomposeIdHom ρX hρid U ≫ k :=
  TwistedOver.hom_ext
    (by rw [comp_twist, comp_twist, twistedQuasiEtalePostcomposeIdHom_twist,
      twistedQuasiEtalePostcomposeIdHom_twist, twistedQuasiEtalePostcompose_map_twist,
      one_mul, mul_one])
    (by
      rw [comp_left, comp_left, twistedQuasiEtalePostcomposeIdHom_left,
        twistedQuasiEtalePostcomposeIdHom_left, twistedQuasiEtalePostcompose_map_left]
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Twisted postcomposition with `𝟙 X` is the identity functor, with trivial twists and
identity arrows as components. -/
def twistedQuasiEtalePostcomposeIdIso :
    twistedQuasiEtalePostcompose (QuasiEtaleTransfer.id X) ρX ρX hρid ≅ 𝟭 _ :=
  NatIso.ofComponents (twistedQuasiEtalePostcomposeIdIsoApp ρX hρid)
    (twistedQuasiEtalePostcomposeIdHom_naturality ρX hρid)

end Identity

end Langlands.Analytic.SpaceOverField

namespace Langlands.Cohomology.SemilinearQuasiEtaleSmoothPullback

open Langlands.Cohomology.SemilinearQuasiEtaleGlobalComparison

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

local instance : (varyingFieldQuasiEtale.{u, v}).ContainsIdentities where
  id_mem X := by
    have hid : fixedFieldMap (K := X.field) (𝟙 X.space) = 𝟙 X := by
      change (Pseudofunctor.CoGrothendieck.ι scalarExtensionPseudofunctor (op X.field)).map
        (𝟙 X.space) = 𝟙 X
      exact (Pseudofunctor.CoGrothendieck.ι scalarExtensionPseudofunctor
        (op X.field)).map_id X.space
    rw [← hid]
    exact varyingFieldEtale_le_quasiEtale _
      (varyingFieldEtale_fixedFieldMap _ (SaturatedAtlasPresentation.etale_of_isIso _))

variable {G : Type z} [Group G] (R : Type (max (u + 1) (v + 1) z w)) [CommRing R]

set_option hygiene false in
local notation "M" => ModuleCat.{max (u + 1) (v + 1) z w} R

variable {X Y Z : SpaceOverField.{u, v}} {f : X ⟶ Y} {g : Y ⟶ Z}
  (hf : QuasiEtaleTransfer f) (hg : QuasiEtaleTransfer g)
  (ρX : G →* Aut X) (ρY : G →* Aut Y) (ρZ : G →* Aut Z)
  (hρf : ∀ t : G, (ρX t).asIso.hom ≫ f = f ≫ (ρY t).asIso.hom)
  (hρg : ∀ t : G, (ρY t).asIso.hom ≫ g = g ≫ (ρZ t).asIso.hom)
  (hρfg : ∀ t : G, (ρX t).asIso.hom ≫ (f ≫ g) = (f ≫ g) ≫ (ρZ t).asIso.hom)

/-- The pullback of module sheaves along `f ≫ g` is the pullback along `g` followed by the
pullback along `f`: at a sheaf `F` and a test object `U`, the component is `F` applied to
the reassociation arrow. -/
def sheafPullbackCompIso :
    sheafPullback.{u, v, z, w} R (hf.trans hg) ρX ρZ hρfg ≅
      sheafPullback.{u, v, z, w} R hg ρY ρZ hρg ⋙ sheafPullback.{u, v, z, w} R hf ρX ρY hρf :=
  NatIso.ofComponents
    (fun F => ObjectProperty.isoMk _ (Functor.isoWhiskerRight
      (NatIso.op (twistedQuasiEtalePostcomposeCompIso hf hg ρX ρY ρZ hρf hρg hρfg)).symm F.obj))
    (fun φ => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ =>
      (φ.hom.naturality _).symm)))

/-- On a test object, the component of `sheafPullbackCompIso` at `F` is `F` applied to the
inverse reassociation arrow. -/
theorem sheafPullbackCompIso_hom_app_hom_app
    (F : Sheaf (twistedTopology ρZ (varyingFieldQuasiEtaleTopology Z)) M)
    (U : TwistedOver varyingFieldQuasiEtale ρX) :
    ((sheafPullbackCompIso.{u, v, z, w} R hf hg ρX ρY ρZ hρf hρg hρfg).hom.app F).hom.app (op U) =
      F.obj.map (twistedQuasiEtalePostcomposeCompInv hf hg ρX ρY ρZ hρf hρg hρfg U).op := rfl

/-- The inverse reassociation arrow at the base, followed by `basePullbackHom` for
`f ≫ g`, is the image of `basePullbackHom` for `f` followed by `basePullbackHom` for
`g`. -/
theorem compInv_base_comp_basePullbackHom :
    twistedQuasiEtalePostcomposeCompInv hf hg ρX ρY ρZ hρf hρg hρfg
        (base varyingFieldQuasiEtale ρX) ≫ basePullbackHom (hf.trans hg) ρX ρZ hρfg =
      (twistedQuasiEtalePostcompose hg ρY ρZ hρg).map (basePullbackHom hf ρX ρY hρf) ≫
        basePullbackHom hg ρY ρZ hρg :=
  TwistedOver.hom_ext
    (by
      rw [comp_twist, comp_twist, basePullbackHom_twist, basePullbackHom_twist,
        twistedQuasiEtalePostcomposeCompInv_twist, twistedQuasiEtalePostcompose_map_twist,
        basePullbackHom_twist])
    (by
      rw [comp_left, comp_left, basePullbackHom_left, basePullbackHom_left,
        twistedQuasiEtalePostcomposeCompInv_left, twistedQuasiEtalePostcompose_map_left,
        basePullbackHom_left]
      exact Category.id_comp _)

/-- Restriction of global sections along `f ≫ g`, transported along `sheafPullbackCompIso`,
is restriction along `g` followed by restriction along `f`. -/
theorem globalSectionsRepPullback_comp :
    globalSectionsRepPullback.{u, v, z, w} R (hf.trans hg) ρX ρZ hρfg ≫
        Functor.whiskerRight (sheafPullbackCompIso.{u, v, z, w} R hf hg ρX ρY ρZ hρf hρg hρfg).hom
          (sheafGlobalSectionsRep.{max (u + 1) (v + 1) z w} (varyingFieldQuasiEtaleTopology X) R
            (ρ := ρX)) =
      globalSectionsRepPullback.{u, v, z, w} R hg ρY ρZ hρg ≫
        Functor.whiskerLeft (sheafPullback.{u, v, z, w} R hg ρY ρZ hρg)
          (globalSectionsRepPullback.{u, v, z, w} R hf ρX ρY hρf) := by
  ext F s
  change (F.obj.map (basePullbackHom (hf.trans hg) ρX ρZ hρfg).op ≫
      F.obj.map (twistedQuasiEtalePostcomposeCompInv hf hg ρX ρY ρZ hρf hρg hρfg
        (base varyingFieldQuasiEtale ρX)).op).hom s =
    (F.obj.map (basePullbackHom hg ρY ρZ hρg).op ≫
      F.obj.map ((twistedQuasiEtalePostcompose hg ρY ρZ hρg).map
        (basePullbackHom hf ρX ρY hρf)).op).hom s
  rw [← F.obj.map_comp, ← F.obj.map_comp, ← op_comp, ← op_comp,
    compInv_base_comp_basePullbackHom]

section IdentitySheaf

variable (hρid : ∀ t : G, (ρX t).asIso.hom ≫ 𝟙 X = 𝟙 X ≫ (ρX t).asIso.hom)

/-- The pullback of module sheaves along `𝟙 X` is the identity functor: at a sheaf `F` and a
test object `U`, the component is `F` applied to the inverse unitor arrow. -/
def sheafPullbackIdIso :
    sheafPullback.{u, v, z, w} R (QuasiEtaleTransfer.id X) ρX ρX hρid ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun F => ObjectProperty.isoMk _ (Functor.isoWhiskerRight
      (NatIso.op (twistedQuasiEtalePostcomposeIdIso ρX hρid)).symm F.obj))
    (fun φ => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ =>
      (φ.hom.naturality _).symm)))

/-- The inverse unitor arrow at the base, followed by `basePullbackHom` for `𝟙 X`, is the
identity. -/
theorem idInv_base_comp_basePullbackHom :
    twistedQuasiEtalePostcomposeIdInv ρX hρid (base varyingFieldQuasiEtale ρX) ≫
        basePullbackHom (QuasiEtaleTransfer.id X) ρX ρX hρid = 𝟙 _ :=
  TwistedOver.hom_ext
    (by rw [comp_twist, basePullbackHom_twist, twistedQuasiEtalePostcomposeIdInv_twist, mul_one,
      id_twist])
    (by
      rw [comp_left, basePullbackHom_left, twistedQuasiEtalePostcomposeIdInv_left, id_left]
      exact Category.id_comp _)

/-- Restriction of global sections along `𝟙 X`, transported along `sheafPullbackIdIso`, is
the identity. -/
theorem globalSectionsRepPullback_id :
    globalSectionsRepPullback.{u, v, z, w} R (QuasiEtaleTransfer.id X) ρX ρX hρid ≫
        Functor.whiskerRight (sheafPullbackIdIso.{u, v, z, w} R ρX hρid).hom
          (sheafGlobalSectionsRep.{max (u + 1) (v + 1) z w} (varyingFieldQuasiEtaleTopology X) R
            (ρ := ρX)) =
      (Functor.leftUnitor _).inv := by
  ext F s
  change (F.obj.map (basePullbackHom (QuasiEtaleTransfer.id X) ρX ρX hρid).op ≫
      F.obj.map (twistedQuasiEtalePostcomposeIdInv ρX hρid
        (base varyingFieldQuasiEtale ρX)).op).hom s = s
  rw [← F.obj.map_comp, ← op_comp, idInv_base_comp_basePullbackHom, op_id, F.obj.map_id]
  rfl

end IdentitySheaf

section Smooth

variable [TopologicalSpace G] [IsTopologicalGroup G]

set_option hygiene false in
local notation "ιSX" => (semilinearCompactLiftSystem ρX).discreteSheafInclusion M
  (twistedTopology ρX (varyingFieldQuasiEtaleTopology X))

/-- The smooth part of `globalSectionsRepPullback_comp`. -/
theorem smoothGlobalSectionsPullback_comp :
    smoothGlobalSectionsPullback.{u, v, z, w} R (hf.trans hg) ρX ρZ hρfg ≫
        Functor.whiskerRight (sheafPullbackCompIso.{u, v, z, w} R hf hg ρX ρY ρZ hρf hρg hρfg).hom
          (sheafGlobalSectionsSmooth.{max (u + 1) (v + 1) z w} (varyingFieldQuasiEtaleTopology X)
            R (ρ := ρX)) =
      smoothGlobalSectionsPullback.{u, v, z, w} R hg ρY ρZ hρg ≫
        Functor.whiskerLeft (sheafPullback.{u, v, z, w} R hg ρY ρZ hρg)
          (smoothGlobalSectionsPullback.{u, v, z, w} R hf ρX ρY hρf) := by
  refine NatTrans.ext (funext fun F => ?_)
  have h := congrArg
    (SmoothRep.smoothPartFunctor.{max (u + 1) (v + 1) z w, z, max (u + 1) (v + 1) z w} R G).map
    (NatTrans.congr_app (globalSectionsRepPullback_comp.{u, v, z, w} R hf hg ρX ρY ρZ hρf hρg hρfg)
      F)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.map_comp] at h
  exact h

/-- The pullback of smooth `G`-sheaves along `f ≫ g` is the pullback along `g` followed by the
pullback along `f`, with the components of `sheafPullbackCompIso`. -/
def gSheafPullbackCompIso :
    gSheafPullback.{u, v, z, w} R (hf.trans hg) ρX ρZ hρfg ≅
      gSheafPullback.{u, v, z, w} R hg ρY ρZ hρg ⋙ gSheafPullback.{u, v, z, w} R hf ρX ρY hρf :=
  NatIso.ofComponents
    (fun F => ObjectProperty.isoMk _
      ((sheafPullbackCompIso.{u, v, z, w} R hf hg ρX ρY ρZ hρf hρg hρfg).app F.obj))
    (fun φ => ObjectProperty.hom_ext _
      ((sheafPullbackCompIso.{u, v, z, w} R hf hg ρX ρY ρZ hρf hρg hρfg).hom.naturality φ.hom))

/-- `smoothGlobalSectionsPullback_comp` on smooth `G`-sheaves. -/
theorem exactGlobalSectionsPullback_comp :
    exactGlobalSectionsPullback.{u, v, z, w} R (hf.trans hg) ρX ρZ hρfg ≫
        Functor.whiskerRight (gSheafPullbackCompIso.{u, v, z, w} R hf hg ρX ρY ρZ hρf hρg hρfg).hom
          (exactGlobalSections.{max (u + 1) (v + 1) z w} (varyingFieldQuasiEtaleTopology X) R
            ιSX) =
      exactGlobalSectionsPullback.{u, v, z, w} R hg ρY ρZ hρg ≫
        Functor.whiskerLeft (gSheafPullback.{u, v, z, w} R hg ρY ρZ hρg)
          (exactGlobalSectionsPullback.{u, v, z, w} R hf ρX ρY hρf) := by
  refine NatTrans.ext (funext fun F => ?_)
  exact NatTrans.congr_app
    (smoothGlobalSectionsPullback_comp.{u, v, z, w} R hf hg ρX ρY ρZ hρf hρg hρfg) F.obj

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem moduleSheaf_enoughInjectives' {C : Type uSite} [Category.{vSite} C]
    (R₀ : Type wCoeff) [CommRing R₀] [EssentiallySmall.{wCoeff} C]
    [LocallySmall.{wCoeff} C] (K : GrothendieckTopology C) :
    EnoughInjectives (Sheaf K (ModuleCat.{wCoeff} R₀)) :=
  haveI : ∀ Y : Cᵒᵖ, HasLimitsOfShape (StructuredArrow Y
      (equivSmallModel.{wCoeff} C).inverse.op) (ModuleCat.{wCoeff} R₀) :=
    fun _ => hasLimitsOfShape_of_essentiallySmall.{wCoeff} _ _
  haveI := hasSheafifyEssentiallySmallSite K (ModuleCat.{wCoeff} R₀)
  haveI := Sheaf.isGrothendieckAbelian_of_essentiallySmall.{wCoeff} K (ModuleCat.{wCoeff} R₀)
  IsGrothendieckAbelian.enoughInjectives

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem twistedHasSheafify' {W : SpaceOverField.{u, v}} (ρ : G →* Aut W) :
    HasSheafify (twistedTopology ρ (varyingFieldQuasiEtaleTopology W)) M :=
  haveI := essentiallySmallSelf.{w} (TwistedOver varyingFieldQuasiEtale ρ)
  hasSheafifyEssentiallySmallSite _ M

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem twistedEnoughInjectives' {W : SpaceOverField.{u, v}} (ρ : G →* Aut W) :
    EnoughInjectives (Sheaf (twistedTopology ρ (varyingFieldQuasiEtaleTopology W)) M) :=
  haveI := essentiallySmallSelf.{w} (TwistedOver varyingFieldQuasiEtale ρ)
  haveI : LocallySmall.{max (u + 1) (v + 1) z w} (TwistedOver varyingFieldQuasiEtale ρ) :=
    ⟨fun _ _ => small_lift.{max (u + 1) (v + 1) z, w} _⟩
  moduleSheaf_enoughInjectives' R _

private abbrev smoothAbelian' {W : SpaceOverField.{u, v}} (ρ : G →* Aut W)
    [refinements : (semilinearCompactLiftSystem ρ).HasFiniteEquivariantRefinements
      (twistedTopology ρ (varyingFieldQuasiEtaleTopology W))] :
    Abelian ((semilinearCompactLiftSystem ρ).DiscreteSheaf M
      (twistedTopology ρ (varyingFieldQuasiEtaleTopology W))) :=
  @discreteSheaf_abelian (TwistedOver varyingFieldQuasiEtale ρ) inferInstance G inferInstance
    inferInstance R inferInstance (semilinearCompactLiftSystem ρ)
    (twistedTopology ρ (varyingFieldQuasiEtaleTopology W)) refinements
    (twistedHasSheafify'.{u, v, z, w} R ρ)

set_option linter.unusedSectionVars false in
private theorem smoothEnoughInjectives' {W : SpaceOverField.{u, v}} (ρ : G →* Aut W)
    [refinements : (semilinearCompactLiftSystem ρ).HasFiniteEquivariantRefinements
      (twistedTopology ρ (varyingFieldQuasiEtaleTopology W))] :
    EnoughInjectives ((semilinearCompactLiftSystem ρ).DiscreteSheaf M
      (twistedTopology ρ (varyingFieldQuasiEtaleTopology W))) :=
  @discreteSheaf_enoughInjectives (TwistedOver varyingFieldQuasiEtale ρ) inferInstance G
    inferInstance inferInstance R inferInstance (semilinearCompactLiftSystem ρ)
    (twistedTopology ρ (varyingFieldQuasiEtaleTopology W)) refinements
    (twistedHasSheafify'.{u, v, z, w} R ρ)
    (twistedEnoughInjectives'.{u, v, z, w} R ρ)

section IdentitySmooth

variable (hρid : ∀ t : G, (ρX t).asIso.hom ≫ 𝟙 X = 𝟙 X ≫ (ρX t).asIso.hom)

/-- The smooth part of `globalSectionsRepPullback_id`. -/
theorem smoothGlobalSectionsPullback_id :
    smoothGlobalSectionsPullback.{u, v, z, w} R (QuasiEtaleTransfer.id X) ρX ρX hρid ≫
        Functor.whiskerRight (sheafPullbackIdIso.{u, v, z, w} R ρX hρid).hom
          (sheafGlobalSectionsSmooth.{max (u + 1) (v + 1) z w} (varyingFieldQuasiEtaleTopology X)
            R (ρ := ρX)) =
      (Functor.leftUnitor _).inv := by
  refine NatTrans.ext (funext fun F => ?_)
  have h := congrArg
    (SmoothRep.smoothPartFunctor.{max (u + 1) (v + 1) z w, z, max (u + 1) (v + 1) z w} R G).map
    (NatTrans.congr_app (globalSectionsRepPullback_id.{u, v, z, w} R ρX hρid) F)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_inv_app,
    Functor.map_comp] at h ⊢
  exact h

/-- The pullback of smooth `G`-sheaves along `𝟙 X` is the identity functor. -/
def gSheafPullbackIdIso :
    gSheafPullback.{u, v, z, w} R (QuasiEtaleTransfer.id X) ρX ρX hρid ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun F => ObjectProperty.isoMk _ ((sheafPullbackIdIso.{u, v, z, w} R ρX hρid).app F.obj))
    (fun φ => ObjectProperty.hom_ext _
      ((sheafPullbackIdIso.{u, v, z, w} R ρX hρid).hom.naturality φ.hom))

/-- `smoothGlobalSectionsPullback_id` on smooth `G`-sheaves. -/
theorem exactGlobalSectionsPullback_id :
    exactGlobalSectionsPullback.{u, v, z, w} R (QuasiEtaleTransfer.id X) ρX ρX hρid ≫
        Functor.whiskerRight (gSheafPullbackIdIso.{u, v, z, w} R ρX hρid).hom
          (exactGlobalSections.{max (u + 1) (v + 1) z w} (varyingFieldQuasiEtaleTopology X) R
            ιSX) =
      (Functor.leftUnitor _).inv := by
  refine NatTrans.ext (funext fun F => ?_)
  exact NatTrans.congr_app (smoothGlobalSectionsPullback_id.{u, v, z, w} R ρX hρid) F.obj

variable [refX : (semilinearCompactLiftSystem ρX).HasFiniteEquivariantRefinements
    (twistedTopology ρX (varyingFieldQuasiEtaleTopology X))]
  [refY : (semilinearCompactLiftSystem ρY).HasFiniteEquivariantRefinements
    (twistedTopology ρY (varyingFieldQuasiEtaleTopology Y))]
  [refZ : (semilinearCompactLiftSystem ρZ).HasFiniteEquivariantRefinements
    (twistedTopology ρZ (varyingFieldQuasiEtaleTopology Z))]

include refX refY refZ in
/-- Composition law for the pullback maps on smooth cohomology: the map along `f ≫ g`,
transported along `gSheafPullbackCompIso`, is the map along `g` followed by the map along
`f` on pullbacks along `g`. -/
theorem smoothCohomologyPullback_comp (q : ℕ) :
    smoothCohomologyPullback.{u, v, z, w} R (hf.trans hg) ρX ρZ hρfg q ≫
        Functor.whiskerRight (gSheafPullbackCompIso.{u, v, z, w} R hf hg ρX ρY ρZ hρf hρg hρfg).hom
          (smoothCohomology.{u, v, z, w} ρX R q) =
      smoothCohomologyPullback.{u, v, z, w} R hg ρY ρZ hρg q ≫
        Functor.whiskerLeft (gSheafPullback.{u, v, z, w} R hg ρY ρZ hρg)
          (smoothCohomologyPullback.{u, v, z, w} R hf ρX ρY hρf q) := by
  let _ := smoothAbelian'.{u, v, z, w} R ρX
  let _ := smoothAbelian'.{u, v, z, w} R ρY
  let _ := smoothAbelian'.{u, v, z, w} R ρZ
  have := smoothEnoughInjectives'.{u, v, z, w} R ρX
  have := smoothEnoughInjectives'.{u, v, z, w} R ρY
  have := smoothEnoughInjectives'.{u, v, z, w} R ρZ
  have := twistedHasSheafify'.{u, v, z, w} R ρX
  have := twistedHasSheafify'.{u, v, z, w} R ρY
  have := twistedHasSheafify'.{u, v, z, w} R ρZ
  have := ExactBaseChange.preservesHomology_comp (gSheafPullback.{u, v, z, w} R hg ρY ρZ hρg)
    (gSheafPullback.{u, v, z, w} R hf ρX ρY hρf)
  have h := ExactBaseChange.exactPullbackNatTrans_comp_whiskerRight
    (exactGlobalSectionsPullback.{u, v, z, w} R (hf.trans hg) ρX ρZ hρfg)
    (gSheafPullbackCompIso.{u, v, z, w} R hf hg ρX ρY ρZ hρf hρg hρfg).hom q
  rw [exactGlobalSectionsPullback_comp, ExactBaseChange.exactPullbackNatTrans_comp] at h
  exact h.symm

include refX in
/-- Identity law for the pullback maps on smooth cohomology: the map along `𝟙 X`, transported
along `gSheafPullbackIdIso`, is the identity. -/
theorem smoothCohomologyPullback_id (q : ℕ) :
    smoothCohomologyPullback.{u, v, z, w} R (QuasiEtaleTransfer.id X) ρX ρX hρid q ≫
        Functor.whiskerRight (gSheafPullbackIdIso.{u, v, z, w} R ρX hρid).hom
          (smoothCohomology.{u, v, z, w} ρX R q) =
      (Functor.leftUnitor _).inv := by
  let _ := smoothAbelian'.{u, v, z, w} R ρX
  have := smoothEnoughInjectives'.{u, v, z, w} R ρX
  have := twistedHasSheafify'.{u, v, z, w} R ρX
  have h := ExactBaseChange.exactPullbackNatTrans_comp_whiskerRight
    (exactGlobalSectionsPullback.{u, v, z, w} R (QuasiEtaleTransfer.id X) ρX ρX hρid)
    (gSheafPullbackIdIso.{u, v, z, w} R ρX hρid).hom q
  rw [exactGlobalSectionsPullback_id, ExactBaseChange.exactPullbackNatTrans_id] at h
  exact h.symm

end IdentitySmooth

end Smooth

end Langlands.Cohomology.SemilinearQuasiEtaleSmoothPullback
