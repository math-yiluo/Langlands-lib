import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-! # Pasting pullback comparisons and passing to limits -/

universe v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.PullbackFamily

/-- A contravariant family of functors with specified identity and composition comparisons. -/
structure Data {C : Type u} [Category.{v} C]
    (A : C → Type u₁) [∀ X, Category.{v₁} (A X)] where
  pull : ∀ {X Y : C}, (X ⟶ Y) → A Y ⥤ A X
  idIso : ∀ X, pull (𝟙 X) ≅ 𝟭 (A X)
  compIso : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), pull (f ≫ g) ≅ pull g ⋙ pull f

variable {C : Type u} [Category.{v} C]
  {A : C → Type u₁} [∀ X, Category.{v₁} (A X)]
  {B : C → Type u₂} [∀ X, Category.{v₂} (B X)]
  {D : C → Type u₃} [∀ X, Category.{v₃} (D X)]

/-- A family of comparison maps from the pullback of a functor value to its value on the
pulled-back object. -/
abbrev Comparison (P : Data A) (Q : Data B) (F : ∀ X, A X ⥤ B X) :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y), F Y ⋙ Q.pull f ⟶ P.pull f ⋙ F X

namespace Comparison

variable {P : Data A} {Q : Data B} {R : Data D}
  {F : ∀ X, A X ⥤ B X} {G : ∀ X, B X ⥤ D X}

/-- Identity compatibility of a family of pullback comparison maps. -/
def RespectsIdentity (α : Comparison P Q F) : Prop :=
  ∀ X (M : A X), (α (𝟙 X)).app M ≫ (F X).map ((P.idIso X).hom.app M) =
    (Q.idIso X).hom.app ((F X).obj M)

/-- Composition compatibility of a family of pullback comparison maps. -/
def RespectsComposition (α : Comparison P Q F) : Prop :=
  ∀ ⦃X Y Z : C⦄ (f : X ⟶ Y) (g : Y ⟶ Z) (M : A Z),
    (α (f ≫ g)).app M ≫ (F X).map ((P.compIso f g).hom.app M) =
      (Q.compIso f g).hom.app ((F Z).obj M) ≫
        (Q.pull f).map ((α g).app M) ≫ (α f).app ((P.pull g).obj M)

/-- Paste two pullback comparisons, using the outer comparison followed by the image of the
inner comparison. -/
def comp (α : Comparison P Q F) (β : Comparison Q R G) :
    Comparison P R (fun X ↦ F X ⋙ G X) := fun {X Y} f ↦
  { app M := (β f).app ((F Y).obj M) ≫ (G X).map ((α f).app M)
    naturality M N a := by
      have hβ := (β f).naturality_assoc ((F Y).map a) ((G X).map ((α f).app N))
      have hα := (α f).naturality a
      simp only [Functor.comp_map] at hβ hα
      simp only [Functor.comp_map, Category.assoc]
      rw [hβ, ← Functor.map_comp, hα, ← Functor.map_comp] }

/-- Pasting preserves the identity equation. -/
theorem comp_respectsIdentity {α : Comparison P Q F} {β : Comparison Q R G}
    (hα : RespectsIdentity α) (hβ : RespectsIdentity β) : RespectsIdentity (comp α β) := by
  intro X M
  simp only [comp, Functor.comp_map, Functor.comp_obj, Category.assoc]
  rw [← Functor.map_comp, hα X M, hβ X ((F X).obj M)]

/-- Pasting preserves the composition equation. -/
theorem comp_respectsComposition {α : Comparison P Q F} {β : Comparison Q R G}
    (hα : RespectsComposition α) (hβ : RespectsComposition β) :
    RespectsComposition (comp α β) := by
  intro X Y Z f g M
  change ((β (f ≫ g)).app ((F Z).obj M) ≫ (G X).map ((α (f ≫ g)).app M)) ≫
      (G X).map ((F X).map ((P.compIso f g).hom.app M)) =
    (R.compIso f g).hom.app ((G Z).obj ((F Z).obj M)) ≫
      (R.pull f).map ((β g).app ((F Z).obj M) ≫ (G Y).map ((α g).app M)) ≫
      (β f).app ((F Y).obj ((P.pull g).obj M)) ≫
        (G X).map ((α f).app ((P.pull g).obj M))
  rw [Category.assoc, ← Functor.map_comp, hα f g M]
  simp only [Functor.map_comp, ← Category.assoc, hβ f g ((F Z).obj M)]
  have hn := (β f).naturality_assoc ((α g).app M) ((G X).map ((α f).app ((P.pull g).obj M)))
  simp only [Functor.comp_map, Functor.comp_obj] at hn
  simp only [Category.assoc]
  rw [← hn]

/-- If the left unit equations hold and each identity comparison map is monic, the
composition equation for two identities implies the identity equation. -/
theorem respectsIdentity_of_respectsComposition {α : Comparison P Q F}
    (hα : RespectsComposition α) (hmono : ∀ X (M : A X), Mono ((α (𝟙 X)).app M))
    (hP : ∀ X (M : A X), (P.compIso (𝟙 X) (𝟙 X)).hom.app M ≫
        (P.idIso X).hom.app ((P.pull (𝟙 X)).obj M) =
      eqToHom (congrArg (fun f : X ⟶ X ↦ (P.pull f).obj M) (Category.id_comp (𝟙 X))))
    (hQ : ∀ X (M : B X), (Q.compIso (𝟙 X) (𝟙 X)).hom.app M ≫
        (Q.idIso X).hom.app ((Q.pull (𝟙 X)).obj M) =
      eqToHom (congrArg (fun f : X ⟶ X ↦ (Q.pull f).obj M) (Category.id_comp (𝟙 X)))) :
    RespectsIdentity α := by
  intro X M
  let p := P.pull (𝟙 X)
  let q := Q.pull (𝟙 X)
  let T := F X
  let I := P.idIso X
  let J := Q.idIso X
  let a := α (𝟙 X)
  let b := a.app M ≫ T.map (I.hom.app M)
  have : Mono (a.app M) := hmono X M
  have : Mono b := mono_comp _ _
  have htransport (f : X ⟶ X) (e : f = 𝟙 X) :
      (α f).app M ≫ T.map (eqToHom (congrArg (fun k ↦ (P.pull k).obj M) e)) =
      eqToHom (congrArg (fun k ↦ (Q.pull k).obj (T.obj M)) e) ≫ a.app M := by
    subst f
    change (α (𝟙 X)).app M ≫ T.map (eqToHom _) = eqToHom _ ≫ (α (𝟙 X)).app M
    simp only [eqToHom_refl, Functor.map_id, Category.id_comp]
    exact Category.comp_id _
  have h₁ : ((α ((𝟙 X) ≫ 𝟙 X)).app M ≫ T.map ((P.compIso (𝟙 X) (𝟙 X)).hom.app M)) ≫
      T.map (I.hom.app (p.obj M)) =
      eqToHom (congrArg (fun f : X ⟶ X ↦ (Q.pull f).obj (T.obj M)) (Category.id_comp (𝟙 X))) ≫
        a.app M := by
    rw [Category.assoc, ← Functor.map_comp, hP X M]
    exact htransport _ (Category.id_comp (𝟙 X))
  have hi : p.map (I.hom.app M) = I.hom.app (p.obj M) := by
    apply (cancel_mono (I.hom.app M)).mp
    exact I.hom.naturality (I.hom.app M)
  have hn : a.app (p.obj M) ≫ T.map (I.hom.app (p.obj M)) =
      q.map (T.map (I.hom.app M)) ≫ a.app M := by
    rw [← hi]
    exact (a.naturality (I.hom.app M)).symm
  have hb : (Q.compIso (𝟙 X) (𝟙 X)).hom.app (T.obj M) ≫ q.map b ≫ b =
      (Q.compIso (𝟙 X) (𝟙 X)).hom.app (T.obj M) ≫ J.hom.app (q.obj (T.obj M)) ≫ b := by
    have hc := calc
      (Q.compIso (𝟙 X) (𝟙 X)).hom.app (T.obj M) ≫ q.map b ≫ b =
          ((Q.compIso (𝟙 X) (𝟙 X)).hom.app (T.obj M) ≫ q.map (a.app M) ≫
            a.app (p.obj M)) ≫ T.map (I.hom.app (p.obj M)) ≫ T.map (I.hom.app M) := by
        simp only [b, Functor.map_comp, Category.assoc, reassoc_of% hn]
      _ = ((α ((𝟙 X) ≫ 𝟙 X)).app M ≫ T.map ((P.compIso (𝟙 X) (𝟙 X)).hom.app M)) ≫
            T.map (I.hom.app (p.obj M)) ≫ T.map (I.hom.app M) := by
        rw [← hα (𝟙 X) (𝟙 X) M]
      _ = (Q.compIso (𝟙 X) (𝟙 X)).hom.app (T.obj M) ≫ J.hom.app (q.obj (T.obj M)) ≫ b := by
        rw [← Category.assoc, h₁, ← hQ X (T.obj M)]
        simp only [b, Category.assoc]
        rfl
    exact hc
  have hmap : q.map b = J.hom.app (q.obj (T.obj M)) :=
    (cancel_epi ((Q.compIso (𝟙 X) (𝟙 X)).hom.app (T.obj M))).mp
      ((cancel_mono b).mp (by simpa only [Category.assoc] using hb))
  have hnJ := J.hom.naturality b
  change q.map b ≫ J.hom.app (T.obj M) = J.hom.app (q.obj (T.obj M)) ≫ b at hnJ
  rw [hmap] at hnJ
  exact ((cancel_epi (J.hom.app (q.obj (T.obj M)))).mp hnJ).symm

end Comparison

section Diagrams

variable (J : Type*) [Category* J]

/-- Pull back a diagram by applying the pullback functor at each object of its index category. -/
def Data.diagram (P : Data A) : Data (fun X ↦ J ⥤ A X) where
  pull f := (Functor.whiskeringRight _ _ _).obj (P.pull f)
  idIso X :=
    NatIso.ofComponents (fun K ↦ Functor.isoWhiskerLeft K (P.idIso X) ≪≫ K.rightUnitor) (by
      intro K L a
      ext j
      simp)
  compIso f g :=
    NatIso.ofComponents
      (fun K ↦ Functor.isoWhiskerLeft K (P.compIso f g) ≪≫ (Functor.associator K _ _).symm) (by
      intro K L a
      ext j
      simp)

namespace Comparison

variable {P : Data A} {Q : Data B} {F : ∀ X, A X ⥤ B X}

/-- The pointwise comparison on diagrams. -/
def diagram (α : Comparison P Q F) :
    Comparison (P.diagram J) (Q.diagram J)
      (fun X ↦ (Functor.whiskeringRight _ _ _).obj (F X)) := fun {_ _} f ↦
  { app K := Functor.whiskerLeft K (α f)
    naturality K L a := by
      ext j
      exact (α f).naturality (a.app j) }

/-- The pointwise comparison on diagrams inherits the identity equation. -/
theorem diagram_respectsIdentity {α : Comparison P Q F} (hα : RespectsIdentity α) :
    RespectsIdentity (diagram J α) := by
  intro X K
  ext j
  simpa [diagram, Data.diagram] using hα X (K.obj j)

/-- The pointwise comparison on diagrams inherits the composition equation. -/
theorem diagram_respectsComposition {α : Comparison P Q F} (hα : RespectsComposition α) :
    RespectsComposition (diagram J α) := by
  intro X Y Z f g K
  ext j
  simpa [diagram, Data.diagram] using hα f g (K.obj j)

variable [∀ X, HasLimitsOfShape J (A X)]

/-- The comparison from the pullback of a limit to the limit of the pulled-back diagram. -/
noncomputable def limitPost (P : Data A) :
    Comparison (P.diagram J) P (fun _ ↦ lim) := fun {_ _} f ↦
  { app K := limit.post K (P.pull f)
    naturality _ _ a := limit.map_post a (P.pull f) }

/-- The limit comparison satisfies the identity equation. -/
theorem limitPost_respectsIdentity (P : Data A) : RespectsIdentity (limitPost J P) := by
  intro X K
  refine limit.hom_ext fun j ↦ ?_
  let ι : K ⋙ P.pull (𝟙 X) ⟶ K := ((P.diagram J).idIso X).hom.app K
  have hι : ι.app j = (P.idIso X).hom.app (K.obj j) := by
    simp [ι, Data.diagram]
  change (limit.post K (P.pull (𝟙 X)) ≫ limMap ι) ≫
      limit.π K j = (P.idIso X).hom.app (limit K) ≫ limit.π K j
  rw [Category.assoc, limMap_π, limit.post_π_assoc, hι]
  exact (P.idIso X).hom.naturality (limit.π K j)

/-- The limit comparison satisfies the composition equation. -/
theorem limitPost_respectsComposition (P : Data A) :
    RespectsComposition (limitPost J P) := by
  intro X Y Z f g K
  refine limit.hom_ext fun j ↦ ?_
  let γ : (K ⋙ P.pull (f ≫ g)) ⟶ (K ⋙ P.pull g) ⋙ P.pull f :=
    ((P.diagram J).compIso f g).hom.app K
  have hγ : γ.app j = (P.compIso f g).hom.app (K.obj j) := by
    simp [γ, Data.diagram]
  change (limit.post K (P.pull (f ≫ g)) ≫ limMap γ) ≫
      limit.π ((K ⋙ P.pull g) ⋙ P.pull f) j =
    ((P.compIso f g).hom.app (limit K) ≫ (P.pull f).map (limit.post K (P.pull g)) ≫
      limit.post (K ⋙ P.pull g) (P.pull f)) ≫ limit.π ((K ⋙ P.pull g) ⋙ P.pull f) j
  simp only [Category.assoc, limMap_π, limit.post_π, limit.post_π_assoc, hγ, ← Functor.map_comp]
  exact (P.compIso f g).hom.naturality (limit.π K j)

end Comparison

end Diagrams

end CategoryTheory.PullbackFamily
