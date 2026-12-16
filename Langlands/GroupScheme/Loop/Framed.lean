import Langlands.GroupScheme.Loop
import Langlands.GroupScheme.TorsorChangeGroup
import Langlands.GroupScheme.Descent.Data

/-! Disc torsors with a section over the puncture. -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Langlands.GroupScheme.Loop

variable {k : CommRingCat.{u}} {A B C : CommAlgCat.{u} k}

/-- The disc over a coefficient algebra, viewed over the original disc. -/
abbrev discSpec (A : CommAlgCat.{u} k) :=
  (algSpec (CommRingCat.of (PowerSeries k))).obj (op ((disc k).obj A))

/-- The punctured disc over a coefficient algebra, viewed over the original disc. -/
abbrev puncturedSpec (A : CommAlgCat.{u} k) :=
  (algSpec (CommRingCat.of (PowerSeries k))).obj (op ((punctured k).obj A))

/-- The inclusion of the puncture. -/
abbrev puncture (A : CommAlgCat.{u} k) : puncturedSpec A ⟶ discSpec A :=
  (algSpec _).map ((restrict k).app A).op

abbrev discSpecMap (f : A ⟶ B) : discSpec B ⟶ discSpec A :=
  (algSpec _).map ((disc k).map f).op

abbrev puncturedSpecMap (f : A ⟶ B) : puncturedSpec B ⟶ puncturedSpec A :=
  (algSpec _).map ((punctured k).map f).op

@[reassoc] theorem puncture_naturality (f : A ⟶ B) :
    (puncture B).left ≫ (discSpecMap f).left = (puncturedSpecMap f).left ≫ (puncture A).left := by
  change (puncture B ≫ discSpecMap f).left = (puncturedSpecMap f ≫ puncture A).left
  unfold puncture discSpecMap puncturedSpecMap
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, (restrict k).naturality]

variable (G : GroupScheme (Spec (CommRingCat.of (PowerSeries k))))

/-- The group on the disc with coefficients in `A`. -/
abbrev discGroup (A : CommAlgCat.{u} k) := (baseChange (discSpec A).hom).obj G

/-- A disc torsor with a choice of section on the punctured disc. -/
structure Framed (A : CommAlgCat.{u} k) where
  P : FppfTorsor (discGroup G A)
  frame : Over.mk (puncture A).left ⟶ P.X

namespace Framed

variable {G} (x y z : Framed G A)

/-- Isomorphism of torsors preserving the chosen section. -/
def Rel : Prop := ∃ e : FppfTorsor.Hom x.P y.P, x.frame ≫ e.iso.hom = y.frame

variable {x y z}

theorem Rel.refl (x : Framed G A) : x.Rel x :=
  ⟨𝟙 x.P, Category.comp_id _⟩

theorem Rel.symm (h : x.Rel y) : y.Rel x := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, ?_⟩
  change y.frame ≫ e.iso.inv = x.frame
  rw [← he, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem Rel.trans (h : x.Rel y) (i : y.Rel z) : x.Rel z := by
  obtain ⟨e, he⟩ := h
  obtain ⟨d, hd⟩ := i
  refine ⟨(show x.P ⟶ y.P from e) ≫ (show y.P ⟶ z.P from d), ?_⟩
  change x.frame ≫ e.iso.hom ≫ d.iso.hom = z.frame
  rw [← Category.assoc, he, hd]

instance : Setoid (Framed G A) where
  r := Rel
  iseqv := ⟨Rel.refl, Rel.symm, Rel.trans⟩

/-- Extend coefficients on the torsor and pull back the section on the puncture. -/
def map (f : A ⟶ B) (x : Framed G A) : Framed G B where
  P := (x.P.pullback (discSpecMap f).left).changeGroup
    (Descent.pullbackComparison (discSpec A).hom (discSpecMap f).left (discSpec B).hom
      (Over.w (discSpecMap f)) G)
  frame := Over.homMk (pullback.lift ((puncturedSpecMap f).left ≫ x.frame.left)
    (puncture B).left (by rw [Category.assoc, Over.w, puncture_naturality]; rfl))
    (pullback.lift_snd _ _ _)

@[reassoc (attr := simp)] theorem map_frame_fst (f : A ⟶ B) (x : Framed G A) :
    (map f x).frame.left ≫ pullback.fst x.P.X.hom (discSpecMap f).left =
      (puncturedSpecMap f).left ≫ x.frame.left :=
  pullback.lift_fst _ _ _

theorem Rel.map (f : A ⟶ B) (h : x.Rel y) : (x.map f).Rel (y.map f) := by
  obtain ⟨e, he⟩ := h
  refine ⟨(e.pullback (discSpecMap f).left).changeGroup
    (Descent.pullbackComparison (discSpec A).hom (discSpecMap f).left (discSpec B).hom
      (Over.w (discSpecMap f)) G), ?_⟩
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · have hm : ((Over.pullback (discSpecMap f).left).map e.iso.hom).left ≫
        pullback.fst y.P.X.hom (discSpecMap f).left =
        pullback.fst x.P.X.hom (discSpecMap f).left ≫ e.iso.hom.left :=
      pullback.lift_fst _ _ _
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun z => (x.map f).frame.left ≫ z) hm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (fun z => z ≫ e.iso.hom.left) (map_frame_fst f x)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    have he' : x.frame.left ≫ e.iso.hom.left = y.frame.left :=
      congrArg (fun z : Over.mk (puncture A).left ⟶ y.P.X => z.left) he
    exact (congrArg (fun z => (puncturedSpecMap f).left ≫ z) he').trans (map_frame_fst f y).symm
  · exact Over.w _ |>.trans (Over.w _).symm

end Framed

/-- The affine Grassmannian on an individual algebra, by isomorphism classes. -/
abbrev Grassmannian (A : CommAlgCat.{u} k) := Quotient (inferInstance : Setoid (Framed G A))

/-- Change of coefficients on framed isomorphism classes. -/
def mapGrassmannian (f : A ⟶ B) : Grassmannian G A → Grassmannian G B :=
  Quotient.map (Framed.map f) (fun _ _ h => Framed.Rel.map f h)

end Langlands.GroupScheme.Loop
