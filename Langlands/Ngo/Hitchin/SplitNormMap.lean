import Langlands.Ngo.Hitchin.DeckNorm

/-! # The norm homomorphism over a framed lift -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u v w d e f

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {G : Type v} [Group G] [Fintype G] {I : Type w} [Fintype I]
  {L : Type d} {M : Type e} [AddCommGroup M] {N : Type f} [AddCommGroup N]
  {B : Scheme.{u}} {X : Over B} {A : Over B} {T C P : Over X.left}
  {rs : C.left.Opens} {π : T ⟶ C} {a : Parameter X C A} {H : CommGroupScheme C.left}

lemma RegularTorusFrame.restrict_comp {V W U : Over C.left}
    (F : RegularTorusFrame rs π P V) (p : W ⟶ V) (q : U ⟶ W) :
    (F.restrict p).restrict q = F.restrict (q ≫ p) := by
  cases F
  simp only [restrict, Over.comp_left, Category.assoc]

namespace UnitRestriction

variable {Z : Scheme.{u}} {p : Z ⟶ (family X A).left}
  {J K : CommGroupScheme (family X A).left}
  (E : UnitRestriction p J) (σ : G →* Aut (Over.mk p))
  (D : PowerCoordinates J K I) (b : Module.Basis I ℤ N) (R : RootDatum L M N)
  (ρ : Representation ℤ G N) (F : RegularTorusChart rs π P H M)
  {V W : Over (family X A).left}
  (S : RegularTorusFrame rs π P ((Over.map a.left).obj V)) (l : V ⟶ Over.mk p)

/-- Evaluate the deck norm in the given frame and return to the specialized group. -/
def normAt : (V ⟶ K.X) →* (V ⟶ (centralizer X H a).X) :=
  (F.chart X a V S).symm.toMonoidHom.comp (E.deckNorm σ (V := V) (l := l.left)
    (Over.w l) D b R ρ)

theorem normAt_chart (y : V ⟶ K.X) :
    F.chart X a V S (E.normAt σ D b R ρ F S l y) =
      E.deckNorm σ (V := V) (l := l.left) (Over.w l) D b R ρ y :=
  (F.chart X a V S).apply_symm_apply _

theorem normAt_natural (h : W ⟶ V) (y : V ⟶ K.X) :
    E.normAt σ D b R ρ F (S.restrict ((Over.map a.left).map h)) (h ≫ l) (h ≫ y) =
      h ≫ E.normAt σ D b R ρ F S l y := by
  let S' := S.restrict ((Over.map a.left).map h)
  apply (F.chart X a W S').injective
  apply MonoidHom.ext
  intro χ
  rw [normAt_chart]
  let u := E.normAt σ D b R ρ F S l y
  have hw := congrArg (fun v => F.ev S' v χ) (baseChangePointsEquiv_naturality a.left H.toGrp h u)
  refine (E.deckNorm_restrict σ (V := V) (l := l.left) (Over.w l) D b R ρ h y χ.toAdd).trans ?_
  rw [← E.normAt_chart σ D b R ρ F S l y]
  exact (hw.trans (F.natural S ((Over.map a.left).map h)
    (baseChangePointsEquiv a.left H.toGrp V u) χ.toAdd)).symm

/-- The norm on tests over the framed scheme. -/
def normPoints (U : Over V.left) :
    (U ⟶ ((GroupScheme.baseChange V.hom).obj K.toGrp).X) →*
      (U ⟶ ((GroupScheme.baseChange V.hom).obj (centralizer X H a).toGrp).X) :=
  (baseChangePointsEquiv V.hom (centralizer X H a).toGrp U).symm.toMonoidHom.comp
    ((E.normAt σ D b R ρ F (S.restrict ((Over.map a.left).map (testProjection V U)))
      (testProjection V U ≫ l)).comp (baseChangePointsEquiv V.hom K.toGrp U).toMonoidHom)

theorem normPoints_natural {U U' : Over V.left} (h : U' ⟶ U)
    (y : U ⟶ ((GroupScheme.baseChange V.hom).obj K.toGrp).X) :
    E.normPoints σ D b R ρ F S l U' (h ≫ y) = h ≫ E.normPoints σ D b R ρ F S l U y := by
  apply (baseChangePointsEquiv V.hom (centralizer X H a).toGrp U').injective
  rw [baseChangePointsEquiv_naturality]
  simp only [normPoints, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply, baseChangePointsEquiv_naturality]
  rw [← normAt_natural, RegularTorusFrame.restrict_comp, ← Functor.map_comp,
    testProjection_natural, ← Category.assoc, testProjection_natural]

/-- The homomorphism of group schemes over the framed scheme obtained from
the product of translates. -/
def splitNormMap :
    (GroupScheme.baseChange V.hom).obj K.toGrp ⟶ (GroupScheme.baseChange V.hom).obj (centralizer X H a).toGrp :=
  homOfPoints (E.normPoints σ D b R ρ F S l) (E.normPoints_natural σ D b R ρ F S l)

theorem splitNormMap_points (U : Over V.left) (y : U ⟶ ((GroupScheme.baseChange V.hom).obj K.toGrp).X) :
    baseChangePointsEquiv V.hom (centralizer X H a).toGrp U
      (y ≫ (E.splitNormMap σ D b R ρ F S l).hom.hom) =
    E.normAt σ D b R ρ F (S.restrict ((Over.map a.left).map (testProjection V U)))
      (testProjection V U ≫ l) (baseChangePointsEquiv V.hom K.toGrp U y) := by
  rw [splitNormMap, comp_homOfPoints]
  exact (baseChangePointsEquiv V.hom (centralizer X H a).toGrp U).apply_symm_apply _

end UnitRestriction
end Langlands.Ngo.Hitchin
