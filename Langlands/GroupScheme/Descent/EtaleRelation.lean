import Langlands.GroupScheme.Descent.ReindexTransport
import Langlands.AlgebraicGeometry.Picard.EquivariantLineBundle

/-! # The étale equivalence relation of an actual Čech datum -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.GroupScheme.Descent.Datum

variable {B S C V Z : Scheme.{u}} {p : S ⟶ B} {G : GroupScheme S} (D : Datum p G)

/-- Two test-scheme points of the group are related by the datum if they are the source
and target of a point of the actual relation scheme. -/
def Related (a b : Z ⟶ G.X.left) : Prop :=
  ∃ r : Z ⟶ D.relationScheme, r ≫ D.source = a ∧ r ≫ D.target = b

/-- The source of the relation scheme is étale when the covering map is. -/
instance etale_source [Etale p] : Etale D.source := by
  change Etale (pullback.fst G.X.hom (fst p))
  infer_instance

/-- The target of the relation scheme is étale when the covering map is. -/
instance etale_target [Etale p] : Etale D.target := by
  change Etale (D.overlap.hom.hom.hom.left ≫ pullback.fst G.X.hom (snd p))
  have : IsIso D.overlap.hom.hom.hom.left :=
    inferInstanceAs (IsIso (((Grp.forget _) ⋙ Over.forget _).map D.overlap.hom))
  infer_instance

/-- The actual étale equivalence relation of a datum along an étale covering map: its chart
is the total space of the group, its relation scheme is the first overlap pullback, and its
two projections are the source and the transported target. -/
def etaleRelation [Etale p] : Langlands.AlgebraicGeometry.EtaleEquivalenceRelation.{u} where
  U := G.X.left
  R := D.relationScheme
  t := D.source
  s := D.target
  mono_lift := D.relation_mono
  refl T a := D.relation_refl T a
  symm T r := D.relation_symm T r
  trans T r r' h := D.relation_trans T r r' h
  etale_t := inferInstance
  etale_s := inferInstance

@[simp] theorem etaleRelation_U [Etale p] : D.etaleRelation.U = G.X.left := rfl
@[simp] theorem etaleRelation_R [Etale p] : D.etaleRelation.R = D.relationScheme := rfl
@[simp] theorem etaleRelation_t [Etale p] : D.etaleRelation.t = D.source := rfl
@[simp] theorem etaleRelation_s [Etale p] : D.etaleRelation.s = D.target := rfl

/-- Relatedness for the étale relation is relatedness for the datum. -/
theorem etaleRelation_related_iff [Etale p] (a b : Z ⟶ G.X.left) :
    D.etaleRelation.Related a b ↔ D.Related a b :=
  Iff.rfl

/-- The relation scheme is the fibre product of the chart over the base with the covering
scheme, through the source and the base coordinate of the target. -/
theorem relation_isPullback :
    IsPullback D.source (D.target ≫ G.X.hom) (G.X.hom ≫ p) p := by
  have h := IsPullback.paste_vert D.source_pullback (IsPullback.of_hasPullback p p)
  rw [← D.target_base] at h
  exact h

/-- The relation with a specified new base coordinate. -/
theorem related_arrow (a : Z ⟶ G.X.left) (b : Z ⟶ S) (h : a ≫ G.X.hom ≫ p = b ≫ p) :
    D.Related a (D.move a b h) :=
  ⟨D.arrow a b h, D.arrow_source a b h, D.arrow_target a b h⟩

/-- A related pair is a transported pair. -/
theorem Related.eq_move {a b : Z ⟶ G.X.left} (h : D.Related a b) :
    ∃ hb : a ≫ G.X.hom ≫ p = (b ≫ G.X.hom) ≫ p, b = D.move a (b ≫ G.X.hom) hb := by
  obtain ⟨r, rfl, rfl⟩ := h
  refine ⟨by simpa only [Category.assoc] using D.relation_point_base r, ?_⟩
  conv_lhs => rw [← D.move_relation r]
  congr 1

/-- Projection to the original group preserves relatedness for every reindexed datum. -/
theorem Related.reindex_fst (t : V ⟶ C) (q : V ⟶ S) (b : C ⟶ B) (w : q ≫ p = t ≫ b)
    {a a' : Z ⟶ ((Langlands.GroupScheme.baseChange q).obj G).X.left}
    (h : (D.reindex t q b w).Related a a') :
    D.Related (a ≫ pullback.fst G.X.hom q) (a' ≫ pullback.fst G.X.hom q) := by
  obtain ⟨hb, ha'⟩ := Datum.Related.eq_move _ h
  rw [ha', D.move_reindex_fst t q b w]
  exact D.related_arrow _ _ _

end Langlands.GroupScheme.Descent.Datum
