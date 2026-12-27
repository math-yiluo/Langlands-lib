import Langlands.Ngo.Nonstandard.CapMapUpper
import WeilConjectures.CategoryTheory.Sites.PushforwardMonoidal
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.CompMonoidal

/-! # Pullback of pairs of sections for the cap action -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
open scoped CategoryTheory.Obj TensorProduct

namespace Langlands.Ngo.Nonstandard.capSections
open Geometry.Perverse

attribute [local instance 100001] WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} (g : Y ⟶ X)

private abbrev Groups (_X : Scheme.{u}) := Ab.{u+1}

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "G" => (g)^*[(Groups X)]
local notation "R" => (g)_*[(Groups X)]
local notation "F" => CondensedRing.upperStar Λ g
local notation "ηg" => CategoryTheory.Adjunction.unit (upperStarLowerStarAdjunction (Groups X) g)
local notation "utt" => CondensedRing.upperStarUnitHom Λ g

/-- The map to the direct image of the underlying sheaf of the module pullback. -/
def pullUnit (M : Modules ℓ X) : M.X ⟶ (R).obj ((F).obj M).X :=
  (ηg).app M.X ≫ (R).map (utt M)

/-- Pull a section back to the base-changed pro-étale neighbourhood. -/
def pullSection (M : Modules ℓ X) (U : X.ProEt) :
    M.X.obj.obj (op U) ⟶ ((F).obj M).X.obj.obj (op ((proEtaleBaseChange g).obj U)) :=
  (pullUnit g M).hom.app (op U)

variable (T M : Modules ℓ X)

private theorem tensor_projection :
    δ G T.X M.X ≫ (utt T ⊗ₘ utt M) ≫ Mod.tensorObjπ ((F).obj T) ((F).obj M) ≫
      (μ F T M).hom = (G).map (Mod.tensorObjπ T M) ≫ utt (T ⊗ M) := by
  rw [derivedCap.upperStar_monoidal_eq, ← Category.assoc (utt T ⊗ₘ utt M),
    ← Category.assoc, ← CondensedRing.map_tensorObjπ_upperStarUnitHom_δ_hom]
  rw [Category.assoc, Category.assoc, ← Mod.comp_hom']
  let := CondensedRing.monoidal_upperStar Λ g
  erw [Functor.Monoidal.δ_μ F, Mod.id_hom',
    Category.comp_id]

private theorem pullUnit_tensor :
    Mod.tensorObjπ T M ≫ pullUnit g (T ⊗ M) =
      (pullUnit g T ⊗ₘ pullUnit g M) ≫ μ R ((F).obj T).X ((F).obj M).X ≫
        (R).map (Mod.tensorObjπ ((F).obj T) ((F).obj M) ≫ (μ F T M).hom) := by
  have h := (upperStarLowerStarAdjunction Ab.{u+1} g).unit_app_tensor_comp_map_δ T.X M.X
  unfold pullUnit
  rw [← Category.assoc, ← Functor.id_map (Mod.tensorObjπ T M), NatTrans.naturality,
    Functor.comp_map, Category.assoc, ← Functor.map_comp, ← tensor_projection,
    Functor.map_comp, ← Category.assoc, h, ← tensorHom_comp_tensorHom_assoc,
    μ_natural_assoc, Category.assoc, ← Functor.map_comp]

local notation "PX" => sheafToPresheaf (ProEt.topology X) (Groups X)
local notation "PY" => sheafToPresheaf (ProEt.topology Y) (Groups X)

private theorem lower_μ (P Q : Sheaf (ProEt.topology Y) Ab.{u+1}) (U : X.ProEt) :
    (μ PX ((R).obj P) ((R).obj Q)).app (op U) ≫ (μ R P Q).hom.app (op U) =
      (μ PY P Q).app (op ((proEtaleBaseChange g).obj U)) :=
  Functor.μ_sheafToPresheaf_app_comp_μ_sheafPushforwardContinuous_app
    (MorphismProperty.Over.pullback @WeaklyEtale ⊤ g) Ab.{u+1} _ _ P Q (op U)

theorem pullSection_tensor (U : X.ProEt) :
    (capSections (𝟙 (T ⊗ M))).app (op U) ≫ pullSection g (T ⊗ M) U =
      (pullSection g T U ⊗ₘ pullSection g M U) ≫
        (capSections (μ F T M)).app (op ((proEtaleBaseChange g).obj U)) := by
  have h := μ_natural PX (pullUnit g T) (pullUnit g M)
  have e : capSections (𝟙 (T ⊗ M)) ≫ (pullUnit g (T ⊗ M)).hom =
      ((pullUnit g T).hom ⊗ₘ (pullUnit g M).hom) ≫
      μ PX ((R).obj ((F).obj T).X) ((R).obj ((F).obj M).X) ≫
      (μ R ((F).obj T).X ((F).obj M).X).hom ≫
      ((R).map (Mod.tensorObjπ ((F).obj T) ((F).obj M) ≫ (μ F T M).hom)).hom := by
    unfold capSections
    simp only [Mod.id_hom', Category.comp_id, Category.assoc]
    change μ PX T.X M.X ≫ (PX).map (Mod.tensorObjπ T M) ≫ (PX).map (pullUnit g (T ⊗ M)) = _
    rw [← Functor.map_comp, pullUnit_tensor, Functor.map_comp, Functor.map_comp,
      ← reassoc_of% h]
    rfl
  have a := congr_app e (op U)
  simp only [NatTrans.comp_app, Monoidal.tensorHom_app, reassoc_of% (lower_μ g _ _ U)] at a
  exact a

end Langlands.Ngo.Nonstandard.capSections
