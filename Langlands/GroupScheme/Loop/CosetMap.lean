import Langlands.GroupScheme.Loop.DiscPoints
import Langlands.GroupScheme.Loop.Grassmannian
import Langlands.GroupScheme.TrivialTorsor

/-! # From loop cosets to framed torsors -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

private def regularPullbackIso {S T : Scheme.{u}} (H : GroupScheme S) (K : GroupScheme T)
    [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    [Flat K.X.hom] [LocallyOfFinitePresentation K.X.hom]
    (q : T ⟶ S) (e : (baseChange q).obj H ≅ K) :
    (((FppfTorsor.trivial H).pullback q).changeGroup e).Hom (FppfTorsor.trivial K) where
  iso := (Grp.forget (Over T)).mapIso e
  equivariant {Z} g x := by
    rw [FppfTorsor.changeGroup_smul]
    let x' : Z ⟶ ((baseChange q).obj H).X := x
    change ((g ≫ e.inv.hom.hom) * x') ≫ e.hom.hom.hom = g * (x' ≫ e.hom.hom.hom)
    rw [MonObj.mul_comp, Category.assoc]
    change (g ≫ (e.inv ≫ e.hom).hom.hom) * _ = _
    rw [e.inv_hom_id]
    exact congrArg (fun z => z * (x' ≫ e.hom.hom.hom)) (Category.comp_id g)

variable {k : CommRingCat.{u}} (G : GroupScheme (Spec (CommRingCat.of (PowerSeries k))))
    {A : CommAlgCat.{u} k}

instance discGroup_flat [Flat G.X.hom] : Flat (discGroup G A).X.hom :=
  inferInstanceAs (Flat (pullback.snd G.X.hom (discSpec A).hom))

instance discGroup_lfp [LocallyOfFinitePresentation G.X.hom] :
    LocallyOfFinitePresentation (discGroup G A).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.snd G.X.hom (discSpec A).hom))

private theorem restrict_unit (s : Over.mk (𝟙 (discSpec A).left) ⟶ (discGroup G A).X) :
    loopEquiv G A (toUnit _ ≫ s) = (inclusion G).app A (positiveEquiv G A s) := by
  rw [toUnit_unique (toUnit (Over.mk (puncture A).left)) (toDisc _)]
  exact restrict_positive G A s

variable [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

/-- The trivial disc torsor with its punctured section specified by `g`. -/
def ofLoop (g : (loop G).obj A) : Framed G A where
  P := FppfTorsor.trivial (discGroup G A)
  frame := (loopEquiv G A).symm g

theorem ofLoop_rel_iff (g h : (loop G).obj A) :
    (ofLoop G g).Rel (ofLoop G h) ↔ g⁻¹ * h ∈ integral G A := by
  let P := FppfTorsor.trivial (discGroup G A)
  constructor
  · rintro ⟨e, he⟩
    change P.Hom P at e
    change (loopEquiv G A).symm g ≫ e.iso.hom = (loopEquiv G A).symm h at he
    rw [P.comp_hom] at he
    change (loopEquiv G A).symm g * (toUnit _ ≫ P.sectionOfHom e) =
      (loopEquiv G A).symm h at he
    have eq := congrArg (loopEquiv G A) he
    rw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, restrict_unit] at eq
    exact ⟨positiveEquiv G A (P.sectionOfHom e), (eq_inv_mul_iff_mul_eq).mpr eq⟩
  · rintro ⟨a, ha⟩
    let s := (positiveEquiv G A).symm a
    refine ⟨P.ofSection s, ?_⟩
    change (loopEquiv G A).symm g ≫ (P.ofSection s).iso.hom = (loopEquiv G A).symm h
    rw [P.comp_ofSection]
    change (loopEquiv G A).symm g * (toUnit _ ≫ s) = (loopEquiv G A).symm h
    apply (loopEquiv G A).injective
    rw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, restrict_unit]
    unfold s
    rw [MulEquiv.apply_symm_apply]
    exact (eq_inv_mul_iff_mul_eq).mp ha

/-- Positive loops change the integral trivialization without changing the class. -/
def ofCoset (A : CommAlgCat.{u} k) : Cosets G A → Grassmannian G A :=
  Quotient.lift (fun g => Quotient.mk _ (ofLoop G g)) (by
    intro g h e
    change QuotientGroup.leftRel (integral G A) g h at e
    rw [QuotientGroup.leftRel_apply] at e
    exact Quotient.sound ((ofLoop_rel_iff G g h).mpr e))

theorem ofCoset_mk (g : (loop G).obj A) :
    ofCoset G A (QuotientGroup.mk g) = Quotient.mk _ (ofLoop G g) := rfl

private theorem section_comparison {S : Scheme.{u}} (H : GroupScheme S)
    {D D' U U' : Over S} (q : D' ⟶ D) (r : U' ⟶ U) (j : U ⟶ D) (j' : U' ⟶ D')
    (g : U ⟶ H.X)
    (t : Over.mk j'.left ⟶ ((baseChange q.left).obj ((baseChange D.hom).obj H)).X)
    (ht : t.left ≫ pullback.fst ((baseChange D.hom).obj H).X.hom q.left =
      r.left ≫ ((sectionsEquiv H j).symm g).left) :
    t ≫ (Descent.pullbackComparison D.hom q.left D'.hom (Over.w q) H).hom.hom.hom =
      (sectionsEquiv H j').symm (r ≫ g) := by
  apply (sectionsEquiv H j').injective
  rw [MulEquiv.apply_symm_apply]
  apply Over.OverMorphism.ext
  erw [sectionsEquiv_left, Over.comp_left, Category.assoc, Descent.pullbackComparison_hom_fst,
    ← Category.assoc, ht, Category.assoc, sectionsEquiv_symm_fst, Over.comp_left]

set_option maxHeartbeats 2000000 in
theorem ofLoop_map_rel {B : CommAlgCat.{u} k} (f : A ⟶ B) (g : (loop G).obj A) :
    ((ofLoop G g).map f).Rel (ofLoop G ((loop G).map f g)) := by
  let e := Descent.pullbackComparison (discSpec A).hom (discSpecMap f).left (discSpec B).hom
    (Over.w (discSpecMap f)) G
  refine ⟨regularPullbackIso (discGroup G A) (discGroup G B) (discSpecMap f).left e, ?_⟩
  exact section_comparison G (discSpecMap f) (puncturedSpecMap f) (puncture A) (puncture B)
    g ((ofLoop G g).map f).frame (Framed.map_frame_fst f (ofLoop G g))

theorem ofCoset_natural {B : CommAlgCat.{u} k} (f : A ⟶ B) (x : Cosets G A) :
    mapGrassmannian G f (ofCoset G A x) = ofCoset G B (mapCosets G f x) :=
  Quotient.inductionOn x (fun g => Quotient.sound (ofLoop_map_rel G f g))

/-- The loop quotient maps naturally to the functor of framed torsors. -/
def cosetMap : cosets G ⋙ uliftFunctor.{u+1,u} ⟶ grassmannian G where
  app A := TypeCat.ofHom (fun x => ofCoset G A x.down)
  naturality {A B} f := by
    ext x
    exact (ofCoset_natural G f x.down).symm

end Langlands.GroupScheme.Loop
