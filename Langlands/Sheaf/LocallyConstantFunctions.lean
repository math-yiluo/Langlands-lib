import Langlands.Sheaf.Equivariant.LocallyConstant
import Mathlib.Topology.Sheaves.Forget
import Mathlib.Topology.Sheaves.Functors

/-! # The module sheaf of locally constant functions on a topological space -/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

set_option autoImplicit false

universe u

namespace Langlands.Sheaf.LocallyConstantFunctions

variable (X : TopCat.{u}) (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]

/-- The inclusion of a smaller open set as a continuous map. -/
def openInclusion {X : TopCat.{u}} {U V : Opens X} (i : V ⟶ U) : C(V, U) where
  toFun x := ⟨x.1, i.le x.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- Locally constant functions on each open set, restricted by composition. -/
def presheaf : X.Presheaf (ModuleCat.{u} R) where
  obj U := ModuleCat.of R (LocallyConstant U.unop M)
  map i := ModuleCat.ofHom (LocallyConstant.comapₗ R (openInclusion i.unop))
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
theorem presheaf_map_apply {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) (s : LocallyConstant U.unop M)
    (x : V.unop) :
    (show LocallyConstant V.unop M from (presheaf X R M).map i s) x = s ⟨x.1, i.unop.le x.2⟩ :=
  rfl

/-- Forgetting the module structure gives the local-predicate presheaf of locally
constant functions. -/
def forgetIso :
    presheaf X R M ⋙ forget (ModuleCat.{u} R) ≅
      TopCat.subpresheafToTypes
        (Equivariant.LocallyConstantSheaf.localPredicate X M).toPrelocalPredicate :=
  NatIso.ofComponents (fun _ =>
    { hom := TypeCat.ofHom (fun s => ⟨s.toFun, s.isLocallyConstant⟩)
      inv := TypeCat.ofHom (fun s => ⟨s.val, s.property⟩) }) (fun _ => rfl)

theorem isSheaf : (presheaf X R M).IsSheaf :=
  (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat.{u} R)) _).mpr
    ((Presheaf.isSheaf_of_iso_iff (forgetIso X R M)).mpr
      (TopCat.subpresheafToTypes.isSheaf
        (Equivariant.LocallyConstantSheaf.localPredicate X M)))

/-- The sheaf of locally constant `M`-valued functions. -/
def sheaf : TopCat.Sheaf (ModuleCat.{u} R) X :=
  ⟨presheaf X R M, isSheaf X R M⟩

variable {X} {Y : TopCat.{u}}

/-- A continuous map restricted to the inverse image of an open set. -/
def preimageMap (f : Y ⟶ X) (U : Opens X) : C((Opens.map f).obj U, U) where
  toFun y := ⟨f y.1, y.2⟩
  continuous_toFun := (f.hom.continuous.comp continuous_subtype_val).subtype_mk _

/-- Composition with a continuous map sends locally constant functions on `X` to
locally constant functions on `Y`. -/
def comapHom (f : Y ⟶ X) :
    sheaf X R M ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).obj (sheaf Y R M) :=
  ObjectProperty.homMk
    { app U := ModuleCat.ofHom (LocallyConstant.comapₗ R (preimageMap f U.unop))
      naturality _ _ _ := rfl }

@[simp]
theorem comapHom_app_apply (f : Y ⟶ X) (U : (Opens X)ᵒᵖ) (s : LocallyConstant U.unop M)
    (y : (Opens.map f).obj U.unop) :
    (show LocallyConstant ((Opens.map f).obj U.unop) M from (comapHom R M f).hom.app U s) y =
      s ⟨f y.1, y.2⟩ :=
  rfl

end Langlands.Sheaf.LocallyConstantFunctions
