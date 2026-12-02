import Mathlib.CategoryTheory.IsomorphismClasses

/-! # Marked lifts and fibres of isomorphism classes at a rigid object -/

noncomputable section

open CategoryTheory

set_option autoImplicit false

namespace Langlands.CategoryTheory.RigidMarkedFibre

universe u v

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-- An object upstairs with a chosen isomorphism from its image to the fixed object. -/
abbrev Marked (P : C ⥤ D) (x : D) := Σ Y : C, P.obj Y ≅ x

/-- A marking-preserving isomorphism gives the equivalence relation on marked objects. -/
def markedSetoid (P : C ⥤ D) (x : D) : Setoid (Marked P x) where
  r Y Z := ∃ e : Y.1 ≅ Z.1, P.mapIso e ≪≫ Z.2 = Y.2
  iseqv := by
    constructor
    · intro Y
      exact ⟨Iso.refl _, by simp⟩
    · rintro Y Z ⟨e, he⟩
      refine ⟨e.symm, ?_⟩
      rw [← he]
      simp
    · rintro Y Z T ⟨e, he⟩ ⟨f, hf⟩
      exact ⟨e ≪≫ f, by rw [Functor.mapIso_trans, Iso.trans_assoc, hf, he]⟩

/-- The isomorphism classes of the marked objects. -/
abbrev MarkedClasses (P : C ⥤ D) (x : D) := Quotient (markedSetoid P x)

/-- The fibre of the unmarked isomorphism-class map over the class of `x`. -/
abbrev ClassFibre (P : C ⥤ D) (x : D) :=
  {q : Quotient (isIsomorphicSetoid C) //
    isomorphismClasses.map P.toCatHom q = Quotient.mk (isIsomorphicSetoid D) x}

/-- Forgetting the marking takes values in the fibre of the unmarked class map. -/
def forget (P : C ⥤ D) (x : D) : MarkedClasses P x → ClassFibre P x :=
  Quotient.lift (fun Y => ⟨Quotient.mk _ Y.1, Quotient.sound ⟨Y.2⟩⟩)
    (fun _ _ ⟨e, _⟩ => Subtype.ext (Quotient.sound ⟨e⟩))

/-- Trivial automorphisms of `x` make forgetting the marking a bijection. -/
def forgetEquiv (P : C ⥤ D) (x : D) [Subsingleton (x ≅ x)] :
    MarkedClasses P x ≃ ClassFibre P x := by
  apply Equiv.ofBijective (forget P x)
  constructor
  · intro y z
    induction y using Quotient.inductionOn with
    | _ Y =>
      induction z using Quotient.inductionOn with
      | _ Z =>
        intro h
        have hc : Quotient.mk (isIsomorphicSetoid C) Y.1 = Quotient.mk _ Z.1 :=
          congrArg Subtype.val h
        obtain ⟨e⟩ := Quotient.exact hc
        refine Quotient.sound ⟨e, ?_⟩
        have hmark : Y.2.symm ≪≫ (P.mapIso e ≪≫ Z.2) = Iso.refl x := Subsingleton.elim _ _
        simpa [← Iso.trans_assoc] using congrArg (fun a => Y.2 ≪≫ a) hmark
  · rintro ⟨q, hq⟩
    obtain ⟨Y, rfl⟩ := Quotient.exists_rep q
    have he : Nonempty (P.obj Y ≅ x) := Quotient.exact hq
    obtain ⟨e⟩ := he
    exact ⟨Quotient.mk _ ⟨Y, e⟩, rfl⟩

variable {C' : Type u} [Category.{v} C'] {P : C ⥤ D} {P' : C' ⥤ D} {x : D}

/-- A comparison of the reductions transports marked classes along the upstairs functor. -/
def mapMarked (F : C ⥤ C') (α : F ⋙ P' ≅ P) : MarkedClasses P x → MarkedClasses P' x :=
  Quotient.map (fun Y => ⟨F.obj Y.1, α.app Y.1 ≪≫ Y.2⟩) (by
    intro Y Z
    rintro ⟨e, he⟩
    refine ⟨F.mapIso e, ?_⟩
    apply Iso.ext
    have he' : P.map e.hom ≫ Z.2.hom = Y.2.hom := congrArg Iso.hom he
    change P'.map (F.map e.hom) ≫ α.hom.app Z.1 ≫ Z.2.hom = α.hom.app Y.1 ≫ Y.2.hom
    rw [← Category.assoc, show P'.map (F.map e.hom) ≫ α.hom.app Z.1 =
      α.hom.app Y.1 ≫ P.map e.hom from α.hom.naturality e.hom, Category.assoc, he'])

/-- Reduction compares the induced map of unmarked class fibres over the same object. -/
def mapFibre (F : C ⥤ C') (α : F ⋙ P' ≅ P) : ClassFibre P x → ClassFibre P' x :=
  fun y => ⟨isomorphismClasses.map F.toCatHom y.1, by
    obtain ⟨Y, hY⟩ := Quotient.exists_rep y.1
    have he : isomorphismClasses.map P'.toCatHom
          (isomorphismClasses.map F.toCatHom y.1) = isomorphismClasses.map P.toCatHom y.1 := by
      rw [← hY]
      exact Quotient.sound ⟨α.app Y⟩
    exact he.trans y.2⟩

/-- Forgetting the marking commutes with any functor that compares with the reduction functor. -/
theorem forget_natural (F : C ⥤ C') (α : F ⋙ P' ≅ P) (y : MarkedClasses P x) :
    forget P' x (mapMarked F α y) = mapFibre F α (forget P x y) := by
  induction y using Quotient.inductionOn with
  | _ Y => rfl

end Langlands.CategoryTheory.RigidMarkedFibre
