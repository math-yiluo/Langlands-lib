import Langlands.Ngo.Hitchin.DiscPatching

/-! # Local modifications with a fixed object on the complement -/

noncomputable section
universe u v w z
open CategoryTheory
namespace Langlands.Ngo.Hitchin.DiscFrames

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type u} {U : Type w} [Category.{v} U]
  {V W : ι → Type w} [∀ i, Category.{v} (V i)] [∀ i, Category.{v} (W i)]
  (L : ∀ i, U ⥤ W i) (D : ∀ i, V i ⥤ W i)

/-- The separate disc modifications of an object on the open, each with
an identification from the reference object over the puncture. -/
abbrev Modifications (A : U) := ∀ i, StructuredArrow ((L i).obj A) (D i)

abbrev Patches := Comma (Functor.pi' L) (Functor.pi D)

abbrev away := Comma.fst (Functor.pi' L) (Functor.pi D)

variable {L D} {A B : U}

/-- Restrict a change of the reference object to all punctures. -/
def change (g : A ⟶ B) : Modifications L D B ⥤ Modifications L D A :=
  Functor.pi (fun i => StructuredArrow.map (T := D i) ((L i).map g))

/-- Assemble the puncture identifications, retaining the given object on the open. -/
def patch (M : Modifications L D A) : Patches L D :=
  ⟨A, fun i => (M i).right, fun i => (M i).hom⟩

/-- An arrow of patches consists of an arrow on the open and compatible
arrows of all modifications after changing the reference along that arrow. -/
def patchHomEquiv (M : Modifications L D A) (N : Modifications L D B) :
    (patch M ⟶ patch N) ≃ Σ g : A ⟶ B, M ⟶ (change (L := L) (D := D) g).obj N where
  toFun f := ⟨f.left, fun i => StructuredArrow.homMk (f.right i) (congrFun f.w.symm i)⟩
  invFun f := ⟨f.1, fun i => (f.2 i).right, funext fun i => (StructuredArrow.w (f.2 i)).symm⟩
  left_inv _ := rfl
  right_inv f := by
    rcases f with ⟨g, f⟩
    rfl

variable (L D A)

/-- Global patch data equipped with an identification over the complement. -/
abbrev Framed := StructuredArrow A (away L D)

/-- Equip assembled data with the identity identification over the complement. -/
def assemble : Modifications L D A ⥤ Framed L D A where
  obj M := StructuredArrow.mk (Y := patch M) (𝟙 A)
  map {M N} f := StructuredArrow.homMk (show patch M ⟶ patch N from
    ⟨𝟙 A, fun i => (f i).right, by
      rw [(Functor.pi' L).map_id A]
      exact (Category.id_comp (patch N).hom).trans
        (funext fun i => (StructuredArrow.w (f i)).symm)⟩) (Category.id_comp _)
  map_id _ := rfl
  map_comp _ _ := by
    apply StructuredArrow.hom_ext
    exact Comma.hom_ext _ _ (Category.id_comp _).symm rfl

instance : (assemble L D A).Faithful where
  map_injective {M N} f g h := by
    funext i
    exact StructuredArrow.hom_ext _ _ (congrArg (fun t => t.right.right i) h)

instance : (assemble L D A).Full where
  map_surjective {M N} f := by
    have e : f.right.left = 𝟙 A := (Category.id_comp _).symm.trans (StructuredArrow.w f)
    have h : (patch M).hom ≫ (Functor.pi D).map f.right.right = (patch N).hom := by
      refine f.right.w.symm.trans ?_
      rw [e, (Functor.pi' L).map_id A]
      exact Category.id_comp (patch N).hom
    refine ⟨fun i => StructuredArrow.homMk (f.right.right i) (congrFun h i), ?_⟩
    apply StructuredArrow.hom_ext
    exact Comma.hom_ext _ _ e.symm rfl

/-- Transfer a given frame to each puncture. -/
def separate (P : Framed L D A) : Modifications L D A :=
  fun i => StructuredArrow.mk (Y := P.right.right i) ((L i).map P.hom ≫ P.right.hom i)

variable [IsGroupoid U]

/-- Changing the open object by its frame gives an isomorphic patch. -/
def assembleIso (P : Framed L D A) : (assemble L D A).obj (separate L D A P) ≅ P := by
  have : IsIso P.hom := IsGroupoid.all_isIso (C := U) P.hom
  exact StructuredArrow.isoMk (Comma.isoMk (asIso P.hom) (Iso.refl _) (by
    rw [Iso.refl_hom, (Functor.pi D).map_id, Category.comp_id]
    rfl)) (Category.id_comp _)

instance : (assemble L D A).EssSurj where
  mem_essImage P := ⟨separate L D A P, ⟨assembleIso L D A P⟩⟩

instance : (assemble L D A).IsEquivalence where

/-- Independent local modifications classify global objects framed on the open. -/
def equivalence {T : Type z} [Category.{v} T] (e : T ≌ Patches L D) :
    Modifications L D A ≌ StructuredArrow A (e.functor ⋙ away L D) :=
  (assemble L D A).asEquivalence.trans
    (StructuredArrow.pre A e.functor (away L D)).asEquivalence.symm

variable {T : Type z} [Category.{v} T] {L D A}

/-- Glue the local modifications, forgetting the frame on the open. -/
def glue (e : T ≌ Patches L D) (A : U) : Modifications L D A ⥤ T :=
  assemble L D A ⋙ StructuredArrow.proj A (away L D) ⋙ e.inverse

/-- All arrows between glued objects, allowing changes of frame on the open. -/
def glueHomEquiv (e : T ≌ Patches L D) (M : Modifications L D A) (N : Modifications L D B) :
    ((glue e A).obj M ⟶ (glue e B).obj N) ≃
      Σ g : A ⟶ B, M ⟶ (change (L := L) (D := D) g).obj N :=
  (e.fullyFaithfulInverse.homEquiv (X := patch M) (Y := patch N)).symm.trans (patchHomEquiv M N)

end Langlands.Ngo.Hitchin.DiscFrames
