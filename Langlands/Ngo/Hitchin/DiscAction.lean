import Langlands.Ngo.Hitchin.DiscDiagonal
import Langlands.Ngo.Hitchin.FramedTwist

/-! # Translation on modifications and the diagonal relation -/

noncomputable section
universe u
open CategoryTheory
open CategoryTheory.Prod (mkHom)

namespace Langlands.Ngo.Hitchin.DiscProduct.FramedAction

open DiscFrames

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

variable {Y Z T U C : Type (u+1)} [Category.{u} Y] [Category.{u} Z]
  [Category.{u} T] [Category.{u} U] [Category.{u} C]
  {r : T ⥤ U} {A : Z} {P : U} {t : Y × T ⥤ T}

/-- Translation of pairs equipped with their open frames. -/
def lift {j : Y ⥤ Z} (B : FramedAction j r A P t) :
    StructuredArrow A j × StructuredArrow P r ⥤ StructuredArrow P r where
  obj x := StructuredArrow.mk (Y := t.obj (x.1.right, x.2.right))
    (B.identify _ _ x.2.hom x.1.hom)
  map {x y} f := StructuredArrow.homMk (t.map (mkHom f.1.right f.2.right)) (by
    have h := B.natural f.1.right f.2.right x.2.hom x.1.hom
    rw [StructuredArrow.w f.2, StructuredArrow.w f.1] at h
    exact h)
  map_id x := StructuredArrow.hom_ext _ _ (t.map_id (x.1.right, x.2.right))
  map_comp f g := StructuredArrow.hom_ext _ _
    (t.map_comp (mkHom f.1.right f.2.right) (mkHom g.1.right g.2.right))

variable {ι : Type u} {V W : ι → Type (u+1)}
  [∀ i, Category.{u} (V i)] [∀ i, Category.{u} (W i)]
  {L : ∀ i, Z ⥤ W i} {D : ∀ i, V i ⥤ W i}
  (e : Y ≌ Patches L D) (d : C ≌ StructuredArrow P r)
  (B : FramedAction (onOpen e) r A P t)

/-- Transport the framed translation to local modifications. -/
def act : Modifications L D A × C ⥤ C :=
  ((framedGlue e A).prod d.functor) ⋙ B.lift ⋙ d.inverse

/-- The same translation with the target retained as a framed global object. -/
def placed (X : Modifications L D A) (M : C) :=
  B.lift.obj ((framedGlue e A).obj X, d.functor.obj M)

/-- Decode a local arrow as an arrow compatible with the translated frame. -/
def decode (X : Modifications L D A) (M N : C) :
    ((act e d B).obj (X, M) ⟶ N) ≃ (placed e d B X M ⟶ d.functor.obj N) :=
  d.toAdjunction'.homEquiv (placed e d B X M) N

/-- Global translation of a fixed pair as the translating torsor varies. -/
def translate (t : Y × T ⥤ T) (Q : T) : Y ⥤ T :=
  ((𝟭 Y).prod' ((Functor.const Y).obj Q)) ⋙ t

variable (M N : C) (R : Y)

local notation "τ" => translate t (Comma.right (d.functor.obj M))

/-- A representative consists of a local translating tuple with an
identification of its gluing and an arrow of local pair modifications. -/
structure Representative where
  source : Presentation e A R
  arrow : (act e d B).obj (source.mods, M) ⟶ N

namespace Representative

variable {e d B M N R} (p q : Representative e d B M N R)

/-- Equality up to changing the local translating tuple. Both the global
comparison and the local arrow must be preserved. -/
def Related : Prop :=
  ∃ f : p.source.mods ⟶ q.source.mods,
    (DiscFrames.glue e A).map f ≫ q.source.compare.hom = p.source.compare.hom ∧
    (act e d B).map (mkHom f (𝟙 M)) ≫ q.arrow = p.arrow

/-- Forget the frame after decoding. -/
def underlying : (τ).obj ((DiscFrames.glue e A).obj p.source.mods) ⟶ (d.functor.obj N).right :=
  (decode e d B _ M N p.arrow).right

/-- Transport the source along the global comparison. -/
def realize : (τ).obj R ⟶ (d.functor.obj N).right :=
  (τ).map p.source.compare.inv ≫ p.underlying

lemma realize_spec : (τ).map p.source.compare.hom ≫ p.realize = p.underlying := by
  rw [realize, ← Category.assoc, ← (τ).map_comp, Iso.hom_inv_id, (τ).map_id, Category.id_comp]

lemma frame_spec : B.identify R _ (d.functor.obj M).hom p.source.frame ≫ r.map p.realize =
    (d.functor.obj N).hom := by
  have h := B.natural p.source.compare.hom (𝟙 (d.functor.obj M).right)
    (d.functor.obj M).hom (glueFrame e p.source.mods).inv
  rw [r.map_id, Category.comp_id] at h
  change _ ≫ r.map ((τ).map p.source.compare.hom) =
    B.identify R _ (d.functor.obj M).hom p.source.frame at h
  rw [← h, Category.assoc, ← r.map_comp, p.realize_spec]
  exact StructuredArrow.w (decode e d B _ M N p.arrow)

lemma arrow_eq_iff (f : p.source.mods ⟶ q.source.mods) :
    (act e d B).map (mkHom f (𝟙 M)) ≫ q.arrow = p.arrow ↔
    (τ).map ((DiscFrames.glue e A).map f) ≫ q.underlying = p.underlying := by
  let v := B.lift.map (mkHom ((framedGlue e A).map f) (𝟙 (d.functor.obj M)))
  have he : (act e d B).map (mkHom f (𝟙 M)) = d.inverse.map v := by
    change d.inverse.map (B.lift.map (mkHom ((framedGlue e A).map f) (d.functor.map (𝟙 M)))) = _
    rw [d.functor.map_id]
  rw [he, ← (decode e d B p.source.mods M N).injective.eq_iff]
  have h := d.toAdjunction'.homEquiv_naturality_left v q.arrow
  change decode e d B p.source.mods M N (d.inverse.map v ≫ q.arrow) =
    v ≫ decode e d B q.source.mods M N q.arrow at h
  rw [h]
  exact ⟨fun h => congrArg (fun k => k.right) h, fun h => StructuredArrow.hom_ext _ _ h⟩

variable [IsGroupoid Z] [IsGroupoid U]

lemma related_iff : p.Related q ↔ p.realize = q.realize := by
  constructor
  · rintro ⟨f, h, a⟩
    apply (cancel_epi ((τ).map p.source.compare.hom)).mp
    rw [p.realize_spec, ← h, (τ).map_comp, Category.assoc, q.realize_spec,
      (p.arrow_eq_iff q f).mp a]
  · intro h
    have e : p.source.frame = q.source.frame := by
      apply (B.identify R _ (d.functor.obj M).hom).injective
      apply (cancel_mono (r.map p.realize)).mp
      rw [p.frame_spec, h, q.frame_spec]
    obtain ⟨f, hf⟩ := (p.source.related_iff q.source).mpr e
    refine ⟨f, hf, (p.arrow_eq_iff q f).mpr ?_⟩
    rw [← q.realize_spec, ← Category.assoc, ← (τ).map_comp, hf, ← h, p.realize_spec]

variable (e d B M N R)

theorem realize_surjective :
    Function.Surjective (realize (e := e) (d := d) (B := B) (M := M) (N := N) (R := R)) := by
  intro g
  let i := B.identify R _ (d.functor.obj M).hom
  obtain ⟨x, hx⟩ := Presentation.frame_surjective e A R
    (i.symm ((d.functor.obj N).hom ≫ inv (r.map g)))
  have hi : i x.frame ≫ r.map g = (d.functor.obj N).hom := by
    rw [hx, i.apply_symm_apply, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have h := B.natural x.compare.hom (𝟙 (d.functor.obj M).right)
    (d.functor.obj M).hom (glueFrame e x.mods).inv
  rw [r.map_id, Category.comp_id] at h
  change (placed e d B x.mods M).hom ≫ r.map ((τ).map x.compare.hom) = i x.frame at h
  let a : placed e d B x.mods M ⟶ d.functor.obj N :=
    StructuredArrow.homMk ((τ).map x.compare.hom ≫ g) (by
      rw [r.map_comp, ← Category.assoc, h, hi])
  refine ⟨⟨x, (decode e d B x.mods M N).symm a⟩, ?_⟩
  change (τ).map x.compare.inv ≫ (decode e d B x.mods M N ((decode e d B x.mods M N).symm a)).right = g
  rw [Equiv.apply_symm_apply]
  change (τ).map x.compare.inv ≫ (τ).map x.compare.hom ≫ g = g
  rw [← Category.assoc, ← (τ).map_comp, Iso.inv_hom_id, (τ).map_id, Category.id_comp]

/-- The relation on representatives with fixed global difference and ends. -/
def changes : Setoid (Representative e d B M N R) where
  r p q := p.Related q
  iseqv := by
    constructor <;> intros <;> simp only [related_iff] at * <;> grind

/-- Global arrows from the translate are the quotient by compatible changes
of the local translating tuple. -/
def quotientEquiv : Quotient (changes e d B M N R) ≃ ((τ).obj R ⟶ (d.functor.obj N).right) :=
  Equiv.ofBijective (Quotient.lift (s := changes e d B M N R) realize
    (fun p q h => (related_iff p q).mp h)) (by
      constructor
      · intro x y
        induction x using Quotient.inductionOn with | _ p =>
        induction y using Quotient.inductionOn with | _ q =>
        exact fun h => Quotient.sound ((related_iff p q).mpr h)
      · intro g
        obtain ⟨p, hp⟩ := realize_surjective e d B M N R g
        exact ⟨Quotient.mk _ p, hp⟩)

end Representative
end Langlands.Ngo.Hitchin.DiscProduct.FramedAction
