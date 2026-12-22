import Langlands.Ngo.Hitchin.FrameModel

/-! # Equivalence with the groupoid of torsors via relative frames -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable {S : Scheme.{u}} {G H : GroupScheme S} {Z : Over S} [ModObj G.X Z]
  {P Q Q' Q'' : QuotientObject G Z} {A : RegularAction P H}

namespace FrameModel

variable (D : FrameModel A Q) (E : FrameModel A Q') (F : FrameModel A Q'')

private theorem exists_map (f : Q ⟶ Q') :
    ∃! u : D.R ⟶ E.R, ∀ {T : Over S} (r : T ⟶ D.R.X) (p : T ⟶ P.P.X),
      E.eval (r ≫ u.iso.hom) p = D.eval r p ≫ f.e.iso.hom := by
  apply E.existsUnique_hom D.R (fun r p => D.eval r p ≫ f.e.iso.hom)
  · intro T V i r p
    rw [← Category.assoc, D.naturality]
  · intro T r p
    rw [Category.assoc, f.comm, D.field]
  · intro T g r p
    rw [D.equivariant, f.e.equivariant]
  · intro T h r p
    rw [D.invariant]

/-- Postcomposition on the torsors of relative frames. -/
def map (f : Q ⟶ Q') : D.R ⟶ E.R := (D.exists_map E f).exists.choose

lemma eval_map (f : Q ⟶ Q') {T : Over S} (r : T ⟶ D.R.X) (p : T ⟶ P.P.X) :
    E.eval (r ≫ (D.map E f).iso.hom) p = D.eval r p ≫ f.e.iso.hom :=
  (D.exists_map E f).exists.choose_spec r p

lemma map_id : D.map D (𝟙 Q) = 𝟙 D.R := by
  apply (D.exists_map D (𝟙 Q)).unique (D.eval_map D (𝟙 Q))
  intro T r p
  change D.eval (r ≫ 𝟙 _) p = D.eval r p ≫ 𝟙 _
  rw [Category.comp_id, Category.comp_id]

lemma map_comp (f : Q ⟶ Q') (g : Q' ⟶ Q'') :
    D.map F (f ≫ g) = D.map E f ≫ E.map F g := by
  apply (D.exists_map F (f ≫ g)).unique (D.eval_map F (f ≫ g))
  intro T r p
  change F.eval (r ≫ (D.map E f).iso.hom ≫ (E.map F g).iso.hom) p =
    D.eval r p ≫ f.e.iso.hom ≫ g.e.iso.hom
  rw [← Category.assoc, E.eval_map, D.eval_map, Category.assoc]

lemma map_injective : Function.Injective (D.map E) := by
  intro f g e
  apply QuotientObject.Hom.ext
  apply Hom.ext
  apply Iso.ext
  let _ := A.action
  apply D.twist.isTwist.hom_ext
  intro T r p
  change lift r p ≫ D.evaluation ≫ f.e.iso.hom = lift r p ≫ D.evaluation ≫ g.e.iso.hom
  rw [D.lift_evaluation_assoc, D.lift_evaluation_assoc, ← D.eval_map E, e, D.eval_map]

lemma map_surjective : Function.Surjective (D.map E) := by
  intro u
  let _ := A.action
  let v := D.twist.map E.twist u (𝟙 P.P) (TwistedTorsor.Compatible.id H P.P)
  have eq {T : Over S} (r : T ⟶ D.R.X) (p : T ⟶ P.P.X) :
      D.eval r p ≫ v.iso.hom = E.eval (r ≫ u.iso.hom) p := by
    rw [← D.lift_evaluation, Category.assoc]
    have e := D.twist.lift_map E.twist u (𝟙 P.P) (TwistedTorsor.Compatible.id H P.P) r p
    change lift r p ≫ D.evaluation ≫ v.iso.hom = lift (r ≫ u.iso.hom) (p ≫ 𝟙 _) ≫ E.evaluation at e
    rw [e, Category.comp_id, E.lift_evaluation]
  have comm : v.iso.hom ≫ Q'.a.hom = Q.a.hom := by
    apply D.twist.isTwist.hom_ext
    intro T r p
    change lift r p ≫ D.evaluation ≫ v.iso.hom ≫ Q'.a.hom = lift r p ≫ D.evaluation ≫ Q.a.hom
    rw [D.lift_evaluation_assoc, D.lift_evaluation_assoc, ← Category.assoc, eq, E.field, D.field]
  let f : Q ⟶ Q' := ⟨v, comm⟩
  exact ⟨f, (D.exists_map E f).unique (D.eval_map E f) fun r p => (eq r p).symm⟩

variable (M : ∀ Q : QuotientObject G Z, FrameModel A Q)

/-- Recover the bundle of frames relative to the chosen reference object. -/
def functor : QuotientObject G Z ⥤ FppfTorsor H where
  obj Q := (M Q).R
  map {Q Q'} f := (M Q).map (M Q') f
  map_id Q := (M Q).map_id
  map_comp {Q Q' Q''} f g := (M Q).map_comp (M Q') (M Q'') f g

instance : (functor M).Faithful where
  map_injective {Q Q'} := (M Q).map_injective (M Q')

instance : (functor M).Full where
  map_surjective {Q Q'} := (M Q).map_surjective (M Q')

/-- Every torsor is recovered from the pair obtained by twisting the reference.
The field descends along the twist since the auxiliary group fixes it. -/
instance [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] : (functor M).EssSurj where
  mem_essImage R := by
    let _ := A.action
    obtain ⟨B⟩ := twistedTorsorStatement R P.P A.commute
    let Y : QuotientObject G Z := ⟨B.Q, B.descend P.a A.fixed⟩
    obtain ⟨f, _, _⟩ := (M Y).existsUnique_hom R (fun r p => lift r p ≫ B.q)
      (fun i r p => comp_lift_assoc i r p B.q) (fun r p => B.lift_descend P.a A.fixed r p)
      B.equivariant B.invariant
    exact ⟨Y, ⟨(asIso f).symm⟩⟩

/-- The identity frame above the reference pair. -/
def identityFrame (D : FrameModel A P) : 𝟙_ (Over S) ⟶ D.R.X :=
  D.rep.homEquiv.symm ⟨⟨fun _ p => p, fun _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩

end FrameModel

namespace RegularAction

variable (A) [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
  (e : ∀ Q, LocallyRelated P Q)

/-- Choose the representing torsors for an entire orbit. -/
def models (Q : QuotientObject G Z) : FrameModel A Q := (A.hasModel Q (e Q)).some

/-- Classify pairs by frames relative to a reference whose field has the
specified regular stabilizer action, assuming local transitivity. -/
def frameEquivalence [IsAffineHom G.X.hom] : QuotientObject G Z ≌ FppfTorsor H := by
  have : (FrameModel.functor (A.models e)).IsEquivalence := ⟨inferInstance, inferInstance, inferInstance⟩
  exact (FrameModel.functor (A.models e)).asEquivalence

end RegularAction
end Langlands.Ngo.Hitchin.DiscProduct
