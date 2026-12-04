import Langlands.Cohomology.SingularCochainSheaf.Partition
import Mathlib.Topology.Sheaves.Stalks

/-! # The sheaf of discontinuous sections of a module sheaf -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace Langlands.Cohomology.SheafPartition

variable {X : TopCat.{u}} {R : Type u} [CommRing R]

section Discontinuous

variable (F : TopCat.Sheaf (ModuleCat.{u} R) X)

/-- Restriction of families of germs to a smaller open set. -/
def dres {U V : Opens X} (h : V ≤ U) :
    ((x : U) → F.presheaf.stalk (x : X)) →ₗ[R] ((x : V) → F.presheaf.stalk (x : X)) where
  toFun s y := s ⟨y.1, h y.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The presheaf of discontinuous sections: over `U`, all families of germs at the points of
`U`. -/
def discPresheaf : X.Presheaf (ModuleCat.{u} R) where
  obj U := ModuleCat.of R ((x : U.unop) → F.presheaf.stalk (x : X))
  map i := ModuleCat.ofHom (dres F i.unop.le)
  map_id _ := rfl
  map_comp _ _ := rfl

lemma discPresheaf_isSheaf : (discPresheaf F).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  have hmem : ∀ x : (iSup U : Opens X), ∃ i, (x : X) ∈ U i := fun x => Opens.mem_iSup.1 x.2
  choose idx hidx using hmem
  refine ⟨fun x => sf (idx x) ⟨x.1, hidx x⟩, ?_, ?_⟩
  · intro i
    funext y
    have h := congrFun (hsf (idx ⟨y.1, Opens.mem_iSup.2 ⟨i, y.2⟩⟩) i)
      ⟨y.1, ⟨hidx ⟨y.1, Opens.mem_iSup.2 ⟨i, y.2⟩⟩, y.2⟩⟩
    exact h
  · intro t ht
    funext x
    exact congrFun (ht (idx x)) ⟨x.1, hidx x⟩

/-- The sheaf of discontinuous sections of `F`. -/
def disc : TopCat.Sheaf (ModuleCat.{u} R) X := ⟨discPresheaf F, discPresheaf_isSheaf F⟩

instance : TopCat.Sheaf.IsFlasque (disc F) where
  epi {U V} i := by
    rw [ModuleCat.epi_iff_surjective]
    intro s
    classical
    refine ⟨fun x => if h : (x : X) ∈ V.unop then s ⟨x, h⟩ else 0, ?_⟩
    funext y
    change (if h : (y : X) ∈ V.unop then s ⟨y, h⟩ else 0) = s y
    split_ifs with h
    · rfl
    · exact absurd y.2 h

/-- The germ map `s ↦ (x ↦ germ of s at x)`. -/
def toDisc : F ⟶ disc F :=
  ObjectProperty.homMk
    { app := fun U => ModuleCat.ofHom
        { toFun := fun s x => F.presheaf.germ U.unop x x.2 s
          map_add' := fun _ _ => by funext x; exact map_add _ _ _
          map_smul' := fun _ _ => by funext x; exact map_smul _ _ _ }
      naturality := fun U V i => by
        ext s
        funext x
        exact (F.presheaf.germ_res_apply i.unop x x.2 s) }

lemma toDisc_app_injective (U : Opens X) :
    Function.Injective ((toDisc F).hom.app (op U)) := by
  intro s t h
  exact TopCat.Presheaf.section_ext F U s t fun x hx => congrFun h ⟨x, hx⟩

instance : Mono (toDisc F) := by
  have : ∀ U, Mono ((toDisc F).hom.app U) := fun U =>
    (ModuleCat.mono_iff_injective _).2 (toDisc_app_injective F U.unop)
  have : Mono (toDisc F).hom := NatTrans.mono_of_mono_app _
  exact (sheafToPresheaf _ _).mono_of_mono_map this

end Discontinuous

section DiscMap

variable {F G : TopCat.Sheaf (ModuleCat.{u} R) X}

/-- The morphism of discontinuous sections induced stalkwise by a morphism of sheaves. -/
def discMap (η : F ⟶ G) : disc F ⟶ disc G :=
  ObjectProperty.homMk
    { app := fun U => ModuleCat.ofHom
        { toFun := fun s x => (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) (x : X)).map η.hom
            (s x)
          map_add' := fun _ _ => by funext x; exact map_add _ _ _
          map_smul' := fun _ _ => by funext x; exact map_smul _ _ _ }
      naturality := fun _ _ _ => rfl }

lemma toDisc_discMap (η : F ⟶ G) : toDisc F ≫ discMap η = η ≫ toDisc G := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U => ?_))
  ext s
  funext x
  exact TopCat.Presheaf.stalkFunctor_map_germ_apply U.unop x x.2 η.hom s

lemma discMap_apply_germ (η : F ⟶ G) (x : X) {U : Opens X} (hx : x ∈ U)
    (s : ToType (F.obj.obj (op U))) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map η.hom (F.presheaf.germ U x hx s) =
      G.presheaf.germ U x hx (η.hom.app (op U) s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx η.hom s

lemma stalk_map_add (η η' : F ⟶ G) (x : X) (a : ToType (F.presheaf.stalk x)) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map (η + η').hom a =
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map η.hom a +
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map η'.hom a := by
  obtain ⟨U, hx, s, rfl⟩ := F.presheaf.exists_germ_eq a
  rw [discMap_apply_germ, discMap_apply_germ, discMap_apply_germ, add_app_apply, map_add]
  rfl

lemma discMap_add (η η' : F ⟶ G) : discMap (η + η') = discMap η + discMap η' := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U => ?_))
  ext s
  funext x
  exact stalk_map_add η η' x (s x)

lemma discMap_zero : discMap (0 : F ⟶ G) = 0 := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U => ?_))
  ext s
  funext x
  obtain ⟨V, hx, t, ht⟩ := F.presheaf.exists_germ_eq (s x)
  change (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) (x : X)).map (0 : F ⟶ G).hom (s x) = 0
  rw [← ht, discMap_apply_germ]
  exact (map_zero _ : G.presheaf.germ V x hx 0 = 0)

lemma discMap_id : discMap (𝟙 F) = 𝟙 (disc F) := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U => ?_))
  ext s
  funext x
  change (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) (x : X)).map (𝟙 F.obj) (s x) = s x
  rw [CategoryTheory.Functor.map_id]
  rfl

lemma vanishesOn_discMap {η : F ⟶ G} {W : Opens X} (h : VanishesOn η W) :
    VanishesOn (discMap η) W := fun V hV s => by
  funext x
  obtain ⟨U, hUW, hx, t, ht⟩ := F.presheaf.exists_le_germ_eq (s x) (hV x.2)
  change (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) (x : X)).map η.hom (s x) = 0
  rw [← ht, discMap_apply_germ, h U hUW t]
  exact map_zero _

end DiscMap

end Langlands.Cohomology.SheafPartition
