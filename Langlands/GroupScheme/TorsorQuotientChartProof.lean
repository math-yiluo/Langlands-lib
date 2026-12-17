import Langlands.GroupScheme.TorsorQuotientChart

/-! # Representation of the point fibres of the tautological quotient chart -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.AlgebraicGeometry
open Langlands.CategoryTheory.PseudofunctorPointFiber (presheaf pullIso)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.FppfTorsor
namespace QuotientObject

variable {S : Scheme.{u}}

section

variable {H : GroupScheme S} [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
  {Y : Over S} [ModObj H.X Y] (A B : QuotientObject H Y)
  (p : 𝟙_ (Over S) ⟶ A.P.X)

/-- Evaluate an isomorphism at a section of its source torsor. -/
def sectionIsoEquiv : (A ≅ B) ≃ {s : 𝟙_ (Over S) ⟶ B.P.X //
    s ≫ B.a.hom = p ≫ A.a.hom} :=
  let z := p ≫ A.a.hom
  let j := (orbitHomEquiv H z A).symm ⟨p, rfl⟩
  (Groupoid.isoEquivHom A B).trans <|
    (asIso j).symm.homFromEquiv.trans (orbitHomEquiv H z B)

lemma sectionIsoEquiv_val (e : A ≅ B) :
    (sectionIsoEquiv A B p e).val = p ≫ e.hom.e.iso.hom := by
  change (1 : 𝟙_ (Over S) ⟶ H.X) ≫ (A.P.ofSection p).iso.hom ≫ e.hom.e.iso.hom = _
  rw [← Category.assoc]
  exact congrArg (· ≫ e.hom.e.iso.hom) (A.P.trivializationEquiv.right_inv p)

end

namespace Chart

/-- A section of a base change is a point over the original base. -/
private def sections (X Y : Over S) :
    (𝟙_ (Over X.left) ⟶ (Over.pullback X.hom).obj Y) ≃ (X ⟶ Y) :=
  (TwistBaseChange.point X.hom Y _).trans
    (Iso.homCongr (Over.isoMk (Iso.refl X.left) (by simp)) (Iso.refl Y))

private lemma sections_left (X Y : Over S) (s : 𝟙_ (Over X.left) ⟶ (Over.pullback X.hom).obj Y) :
    (sections X Y s).left = s.left ≫ pullback.fst Y.hom X.hom := by
  change 𝟙 _ ≫ (s.left ≫ pullback.fst Y.hom X.hom) ≫ 𝟙 _ = _
  simp

attribute [local instance] TwistBaseChange.action

variable (G : GroupScheme S) [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
  (Z : Over S) [ModObj G.X Z] {X T W : Over S}

private def unit : 𝟙_ (Over Z.left) ⟶ (chart G Z).P.X :=
  (1 : 𝟙_ (Over Z.left) ⟶ ((baseChange Z.hom).obj G).X)

private lemma unit_image :
    (unit G Z).left ≫ (chart G Z).a.hom.left ≫ pullback.fst Z.hom Z.hom = 𝟙 Z.left := by
  let : Flat ((baseChange Z.hom).obj G).X.hom :=
    inferInstanceAs (Flat (pullback.snd G.X.hom Z.hom))
  let : LocallyOfFinitePresentation ((baseChange Z.hom).obj G).X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd G.X.hom Z.hom))
  have h : unit G Z ≫ (chart G Z).a.hom = tautologicalSection Z :=
    orbit_unit ((baseChange Z.hom).obj G) (tautologicalSection Z)
  have h' := congrArg (fun y => (TwistBaseChange.point Z.hom Z _ y).left) h
  rw [tautologicalSection, Equiv.apply_symm_apply] at h'
  rw [← Category.assoc]
  exact h'

/-- The unit of the chart torsor pulled back along `a`. -/
private def origin (a : X ⟶ Z) : 𝟙_ (Over X.left) ⟶ (restrict G Z a (chart G Z)).P.X :=
  (sections (Over.mk a.left) (chart G Z).P.X).symm
    (toUnit (Over.mk a.left) ≫ unit G Z)

@[reassoc] private lemma origin_projection (a : X ⟶ Z) :
    (origin G Z a).left ≫ projection G a (chart G Z).P = a.left ≫ (unit G Z).left := by
  refine (sections_left (Over.mk a.left) (chart G Z).P.X (origin G Z a)).symm.trans ?_
  rw [origin, Equiv.apply_symm_apply]
  rfl

private lemma origin_image (a : X ⟶ Z) :
    sections X Z (origin G Z a ≫ (restrict G Z a (chart G Z)).a.hom) = a := by
  apply Over.OverMorphism.ext
  rw [sections_left, Over.comp_left, Category.assoc, restrict_fst, origin_projection_assoc,
    unit_image, Category.comp_id]

private def image (B : Fiber G Z X) (s : 𝟙_ (Over X.left) ⟶ B.P.X) : X ⟶ Z :=
  sections X Z (s ≫ B.a.hom)

private def overMapEquiv (B : Fiber G Z X) (a : X ⟶ Z) :
    (restrict G Z a (chart G Z) ≅ B) ≃ {s // image G Z B s = a} := by
  letI : Flat ((baseChange X.hom).obj G).X.hom :=
    inferInstanceAs (Flat (pullback.snd G.X.hom X.hom))
  letI : LocallyOfFinitePresentation ((baseChange X.hom).obj G).X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd G.X.hom X.hom))
  refine (sectionIsoEquiv _ B (origin G Z a)).trans (Equiv.subtypeEquivRight fun s => ?_)
  exact (sections X Z).injective.eq_iff.symm.trans (by rw [origin_image]; rfl)

private lemma overMapEquiv_val (B : Fiber G Z X) (a : X ⟶ Z)
    (e : restrict G Z a (chart G Z) ≅ B) :
    (overMapEquiv G Z B a e).val = origin G Z a ≫ e.hom.e.iso.hom := by
  let : Flat ((baseChange X.hom).obj G).X.hom :=
    inferInstanceAs (Flat (pullback.snd G.X.hom X.hom))
  let : LocallyOfFinitePresentation ((baseChange X.hom).obj G).X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd G.X.hom X.hom))
  exact sectionIsoEquiv_val _ _ _ e

variable (Q : Fiber G Z T)

private abbrev Points (b : X ⟶ T) :=
  Σ a : X ⟶ Z, restrict G Z a (chart G Z) ≅ restrict G Z b Q

private def eval (b : X ⟶ T) : Points G Z Q b ≃ (Over.mk b.left ⟶ Q.P.X) :=
  let B := restrict G Z b Q
  (Equiv.sigmaCongrRight (overMapEquiv G Z B)).trans <|
    (Equiv.sigmaFiberEquiv (image G Z B)).trans (sections (Over.mk b.left) Q.P.X)

private lemma eval_left (b : X ⟶ T) (a : X ⟶ Z)
    (e : restrict G Z a (chart G Z) ≅ restrict G Z b Q) :
    (eval G Z Q b ⟨a, e⟩).left =
      (origin G Z a).left ≫ e.hom.e.iso.hom.left ≫ projection G b Q.P := by
  refine (sections_left (Over.mk b.left) Q.P.X (overMapEquiv G Z (restrict G Z b Q) a e).val).trans ?_
  rw [overMapEquiv_val, Over.comp_left, Category.assoc]
  rfl

section Naturality

variable (g : W ⟶ X) (a : X ⟶ Z)

private lemma comparison_inv_projection :
    ((reindexComp G Z g a).inv.app (chart G Z)).e.iso.hom.left ≫
      projection G g (restrict G Z a (chart G Z)).P ≫ projection G a (chart G Z).P =
        projection G (g ≫ a) (chart G Z).P := by
  let A := chart G Z
  let c := reindexComp G Z g a
  have h : (c.hom.app A).e.iso.hom.left ≫ projection G (g ≫ a) A.P =
      projection G g (restrict G Z a A).P ≫ projection G a A.P :=
    reindexComp_projection G g a A.P
  have k : (c.inv.app A).e.iso.hom.left ≫ (c.hom.app A).e.iso.hom.left = 𝟙 _ :=
    congrArg (fun v => v.e.iso.hom.left) (c.inv_hom_id_app A)
  rw [← h, ← Category.assoc, k, Category.id_comp]

private lemma origin_base (b : X ⟶ Z) :
    (origin G Z b).left ≫ (restrict G Z b (chart G Z)).P.X.hom = 𝟙 X.left :=
  Over.w (origin G Z b)

@[reassoc] private lemma origin_naturality :
    (origin G Z (g ≫ a)).left ≫ ((reindexComp G Z g a).inv.app (chart G Z)).e.iso.hom.left ≫
      projection G g (restrict G Z a (chart G Z)).P = g.left ≫ (origin G Z a).left := by
  let A := chart G Z
  let B := restrict G Z a A
  let D := restrict G Z (g ≫ a) A
  let c := (reindexComp G Z g a).inv.app A
  have h : projection G g B.P ≫ B.P.X.hom = (restrict G Z g B).P.X.hom ≫ g.left :=
    pullback.condition
  have k : c.e.iso.hom.left ≫ (restrict G Z g B).P.X.hom = D.P.X.hom := Over.w c.e.iso.hom
  apply pullback.hom_ext (f := A.P.X.hom) (g := a.left)
  · change (_ ≫ _ ≫ _) ≫ projection G a A.P = (_ ≫ _) ≫ projection G a A.P
    rw [Category.assoc, Category.assoc, comparison_inv_projection, origin_projection,
      Over.comp_left, Category.assoc, Category.assoc, origin_projection]
  · change (_ ≫ _ ≫ _) ≫ B.P.X.hom = (_ ≫ _) ≫ B.P.X.hom
    rw [Category.assoc, Category.assoc, h, ← Category.assoc c.e.iso.hom.left, k,
      ← Category.assoc, origin_base, Category.assoc, origin_base]
    exact (Category.id_comp g.left).trans (Category.comp_id g.left).symm

-- Separate the coherence calculation from the specific groupoids.
private lemma pullIso_composite {C : Type (u + 1)} [Category.{u} C]
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u+1}) {D E L M : C}
    (A : F.obj (.mk (op D))) (B : F.obj (.mk (op E)))
    (f : L ⟶ D) (h : L ⟶ E) (k : M ⟶ L)
    (e : (F.map f.op.toLoc).toFunctor.obj A ≅ (F.map h.op.toLoc).toFunctor.obj B) :
    pullIso (F := F) (M₁ := A) (M₂ := B) (f₁ := f) (f₂ := h) e k (k ≫ f) (k ≫ h) rfl rfl =
      (Cat.Hom.toNatIso (F.mapComp f.op.toLoc k.op.toLoc)).app A ≪≫
        (F.map k.op.toLoc).toFunctor.mapIso e ≪≫
          ((Cat.Hom.toNatIso (F.mapComp h.op.toLoc k.op.toLoc)).app B).symm := by
  simp only [pullIso, op_comp, Quiver.Hom.comp_toLoc, Pseudofunctor.mapComp'_eq_mapComp]

private lemma eval_pull (b : X ⟶ T)
    (e : restrict G Z a (chart G Z) ≅ restrict G Z b Q) :
    (eval G Z Q (g ≫ b) ⟨g ≫ a, ((reindexComp G Z g a).app (chart G Z)).symm ≪≫
      (reindex G Z g).mapIso e ≪≫ (reindexComp G Z g b).app Q⟩).left =
        g.left ≫ (eval G Z Q b ⟨a, e⟩).left := by
  refine (eval_left G Z Q (g ≫ b) (g ≫ a) _).trans ?_
  refine Eq.trans ?_ (congrArg (g.left ≫ ·) (eval_left G Z Q b a e)).symm
  change (origin G Z (g ≫ a)).left ≫
    (((reindexComp G Z g a).inv.app (chart G Z)).e.iso.hom.left ≫
      ((FppfTorsor.reindex G g).map e.hom.e).iso.hom.left ≫
      (reindexCompHom G g b Q.P).iso.hom.left) ≫ projection G (g ≫ b) Q.P = _
  have h := reindex_map_projection_assoc G g
    (Q := (FppfTorsor.reindex G b).obj Q.P) e.hom.e (projection G b Q.P)
  rw [Category.assoc, Category.assoc, reindexComp_projection, h]
  exact origin_naturality_assoc G Z g a (e.hom.e.iso.hom.left ≫ projection G b Q.P)

end Naturality

section

variable (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u+1})
    {Y T : Over S} (A : F.obj (.mk (op Y))) (B : F.obj (.mk (op T))) (P : Over T.left)
    (ev : ∀ {X : Over S} (b : X ⟶ T),
      (Σ a : X ⟶ Y, (F.map a.op.toLoc).toFunctor.obj A ≅
        (F.map b.op.toLoc).toFunctor.obj B) ≃ (Over.mk b.left ⟶ P))
    (nat : ∀ {X W : Over S} (g : W ⟶ X) (a : X ⟶ Y) (b : X ⟶ T)
      (e : (F.map a.op.toLoc).toFunctor.obj A ≅ (F.map b.op.toLoc).toFunctor.obj B),
      (ev (g ≫ b) ⟨g ≫ a, (Cat.Hom.toNatIso (F.mapComp a.op.toLoc g.op.toLoc)).app A ≪≫
        (F.map g.op.toLoc).toFunctor.mapIso e ≪≫
          ((Cat.Hom.toNatIso (F.mapComp b.op.toLoc g.op.toLoc)).app B).symm⟩).left =
            g.left ≫ (ev b ⟨a, e⟩).left)

include nat in
private lemma eval_pull' {X W : Over S} (g : W ⟶ X) (a : X ⟶ Y) (b : X ⟶ T) (b' : W ⟶ T)
    (hb : g ≫ b = b')
    (e : (F.map a.op.toLoc).toFunctor.obj A ≅ (F.map b.op.toLoc).toFunctor.obj B) :
    (ev b' ⟨g ≫ a, pullIso (F := F) (M₁ := A) (M₂ := B) (f₁ := a) (f₂ := b)
      e g (g ≫ a) b' rfl hb⟩).left = g.left ≫ (ev b ⟨a, e⟩).left := by
  subst b'
  rw [pullIso_composite]
  exact nat g a b e

include nat in
private def assemble : T.iteratedSliceBackward.op ⋙ presheaf F A B ≅ yoneda.obj P :=
  NatIso.ofComponents (fun V => (ev (T.iteratedSliceBackward.obj V.unop).hom).toIso)
    (by
      intro V V' f
      apply ConcreteCategory.hom_ext
      rintro ⟨a, e⟩
      apply Over.OverMorphism.ext
      let g := T.iteratedSliceBackward.map f.unop
      exact eval_pull' F A B P ev nat g.left a _ _ g.w e)

end

set_option maxHeartbeats 2000000 in
private def evalIso :
    T.iteratedSliceBackward.op ⋙ presheaf (pseudofunctor G Z) (chart G Z) Q ≅
      yoneda.obj Q.P.X :=
  assemble (pseudofunctor G Z) (chart G Z) Q Q.P.X
    (fun b => eval G Z Q b) (by
      intro X W g a b e
      exact eval_pull G Z Q g a b e)

end Chart

attribute [local instance] TwistBaseChange.action

/-- The fibre of the tautological chart over a pair is its underlying torsor. -/
def chartFiberIso (G : GroupScheme S) [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (Z : Over S) [ModObj G.X Z] {T : Over S} (Q : Fiber G Z T) :
    (AlgebraicSpace.schemeYoneda T.left).obj Q.P.X ≅
      Stacks.pointFiberPresheaf (quotient G Z) (chart G Z) Q :=
  Functor.isoWhiskerRight (Chart.evalIso G Z Q).symm uliftFunctor.{u+1} ≪≫
    Functor.isoWhiskerLeft T.iteratedSliceBackward.op
      (Langlands.CategoryTheory.PseudofunctorHomLift.presheafIso.{u+1}
        (F := pseudofunctor G Z) (chart G Z) Q).symm

end QuotientObject

/-- Every point fibre of the quotient chart is represented by the given torsor. -/
theorem quotientChartStatement : QuotientChartStatement.{u} := by
  intro S G _ _ Z _ T Q
  exact ⟨QuotientObject.chartFiberIso G Z Q⟩

end Langlands.GroupScheme.FppfTorsor
