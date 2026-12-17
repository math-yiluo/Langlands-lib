import Langlands.GroupScheme.TorsorClassifyingPrestack
import Langlands.GroupScheme.TorsorPatchSection

/-! # Pointwise coordinates on a patched scheme -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Langlands.GroupScheme.FppfTorsor.Cartier

open ArrowDescent (groupPt groupPt_left group_ext)

variable {S : Scheme.{u}} {G : GroupScheme S} {U D K T V X Y : Over S}
    {P Q : Fiber G U} {i : K ⟶ U} {j : K ⟶ D}

/-- A Cartesian identification of the scheme of a local torsor with a restriction of `X`. -/
structure Chart (X : Over S) (P : Fiber G U) where
  p : P.X.left ⟶ X.left
  square : IsPullback p P.X.hom X.hom U.hom

/-- Points of a local torsor on a test scheme with a specified map to the piece. -/
abbrev Pt (P : Fiber G U) (a : T ⟶ U) := Over.mk a.left ⟶ P.X

abbrev changeTest (a : T ⟶ U) (t : V ⟶ T) : Over.mk (t ≫ a).left ⟶ Over.mk a.left :=
  Over.homMk t.left rfl

lemma changeTest_group (a : T ⟶ U) (t : V ⟶ T) (g : T ⟶ G.X) :
    changeTest a t ≫ groupPt G a g = groupPt G (t ≫ a) (t ≫ g) := by
  apply group_ext (X := U)
  change (t.left ≫ (groupPt G a g).left) ≫ pullback.fst G.X.hom U.hom = _
  rw [Category.assoc, groupPt_left, groupPt_left]
  rfl

namespace Chart
variable (C : Chart X P) (B : Chart Y Q)

/-- Projection of a local point, with inverse given by the pullback property. -/
def point (a : T ⟶ U) : Pt P a ≃ (T ⟶ X) where
  toFun x := Over.homMk (x.left ≫ C.p) (by
    rw [Category.assoc, C.square.w, ← Category.assoc, Over.w x]
    exact Over.w a)
  invFun x := Over.homMk (C.square.lift x.left a.left ((Over.w x).trans (Over.w a).symm))
    (C.square.lift_snd _ _ _)
  left_inv x := by
    apply Over.OverMorphism.ext
    apply C.square.hom_ext
    · exact C.square.lift_fst _ _ _
    · exact (Over.w _).trans (Over.w x).symm
  right_inv x := Over.OverMorphism.ext (C.square.lift_fst _ _ _)

lemma point_pre (a : T ⟶ U) (t : V ⟶ T) (x : Pt P a) :
    t ≫ C.point a x = C.point (t ≫ a) (changeTest a t ≫ x) :=
  Over.OverMorphism.ext (Category.assoc t.left x.left C.p).symm

/-- The action on points of `X` computed using a factorization through `U`. -/
def act (a : T ⟶ U) (g : T ⟶ G.X) (x : T ⟶ X) : T ⟶ X :=
  C.point a (groupPt G a g • (C.point a).symm x)

lemma act_point (a : T ⟶ U) (g : T ⟶ G.X) (x : Pt P a) :
    C.act a g (C.point a x) = C.point a (groupPt G a g • x) := by
  rw [act, Equiv.symm_apply_apply]

lemma act_pre (a : T ⟶ U) (t : V ⟶ T) (g : T ⟶ G.X) (x : T ⟶ X) :
    t ≫ C.act a g x = C.act (t ≫ a) (t ≫ g) (t ≫ x) := by
  obtain ⟨x, rfl⟩ := (C.point a).surjective x
  rw [act_point, point_pre, point_pre, ModObj.comp_smul, changeTest_group, act_point]

lemma act_one (a : T ⟶ U) (x : T ⟶ X) : C.act a 1 x = x := by
  rw [act, map_one, one_smul, Equiv.apply_symm_apply]

lemma act_mul (a : T ⟶ U) (g h : T ⟶ G.X) (x : T ⟶ X) :
    C.act a (g * h) x = C.act a g (C.act a h x) := by
  simp only [act, map_mul, mul_smul, Equiv.symm_apply_apply]

lemma simple (a : T ⟶ U) (x y : T ⟶ X) : ∃! g : T ⟶ G.X, C.act a g x = y := by
  obtain ⟨x, rfl⟩ := (C.point a).surjective x
  obtain ⟨y, rfl⟩ := (C.point a).surjective y
  obtain ⟨g, hg, hu⟩ := P.simplyTransitive x y
  refine ⟨(groupPt G a).symm g, ?_, ?_⟩
  · dsimp only
    rw [act_point, MulEquiv.apply_symm_apply, hg]
  · intro h hh
    rw [act_point] at hh
    apply (groupPt G a).injective
    rw [MulEquiv.apply_symm_apply]
    exact hu _ ((C.point a).injective hh)

/-- Transport a local arrow through two Cartesian identifications. -/
def send (f : P ⟶ Q) (a : T ⟶ U) (x : T ⟶ X) : T ⟶ Y :=
  B.point a ((C.point a).symm x ≫ f.iso.hom)

lemma send_point (f : P ⟶ Q) (a : T ⟶ U) (x : Pt P a) :
    C.send B f a (C.point a x) = B.point a (x ≫ f.iso.hom) := by
  rw [send, Equiv.symm_apply_apply]

lemma send_pre (f : P ⟶ Q) (a : T ⟶ U) (t : V ⟶ T) (x : T ⟶ X) :
    t ≫ C.send B f a x = C.send B f (t ≫ a) (t ≫ x) := by
  obtain ⟨x, rfl⟩ := (C.point a).surjective x
  rw [send_point, point_pre, point_pre, send_point, Category.assoc]

lemma send_act (f : P ⟶ Q) (a : T ⟶ U) (g : T ⟶ G.X) (x : T ⟶ X) :
    C.send B f a (C.act a g x) = B.act a g (C.send B f a x) := by
  obtain ⟨x, rfl⟩ := (C.point a).surjective x
  rw [act_point, send_point, send_point, act_point, f.equivariant]

/-- The Cartesian identification for an actual pullback. -/
def canonical (L : FppfTorsor G) (U : Over S) : Chart (G := G) (U := U) L.X (L.pullback U.hom) :=
  ⟨_, IsPullback.of_hasPullback L.X.hom U.hom⟩

lemma canonical_act (L : FppfTorsor G) (a : T ⟶ U) (g : T ⟶ G.X) (x : T ⟶ L.X) :
    (canonical L U).act a g x = g • x := by
  obtain ⟨x, rfl⟩ := ((canonical L U).point a).surjective x
  rw [act_point]
  let b : T ⟶ (Over.map U.hom).obj (Over.mk a.left) := Over.homMk (𝟙 _) (by simp)
  have ev (z : Pt (G := G) (U := U) (L.pullback U.hom) a) :
      (canonical L U).point a z = b ≫ L.pullbackPointsEquiv U.hom _ z :=
    Over.OverMorphism.ext (Category.id_comp _).symm
  rw [ev, ev, pullbackPointsEquiv_smul, ModObj.comp_smul]
  congr 1
  apply Over.OverMorphism.ext
  change 𝟙 _ ≫ (groupPt G a g).left ≫ pullback.fst G.X.hom U.hom = g.left
  rw [Category.id_comp, groupPt_left]

/-- Composing two pullback squares gives coordinates after further restriction. -/
def restrict (i : K ⟶ U) : Chart X ((reindex G i).obj P) where
  p := projection G i P ≫ C.p
  square := by
    have h := (IsPullback.of_hasPullback P.X.hom i.left).paste_horiz C.square
    rw [Over.w i] at h
    exact h

/-- Forget the extra pullback coordinate of a point on the overlap. -/
def project (i : K ⟶ U) (a : T ⟶ K) (x : Pt ((reindex G i).obj P) a) : Pt P (a ≫ i) :=
  (Over.homMk (𝟙 _) (by simp) : Over.mk (a ≫ i).left ⟶ (Over.map i.left).obj (Over.mk a.left)) ≫
    P.pullbackPointsEquiv i.left _ x

lemma project_left (a : T ⟶ K) (x : Pt ((reindex G i).obj P) a) :
    (project i a x).left = x.left ≫ projection G i P := Category.id_comp _

lemma point_restrict (a : T ⟶ K) (x : Pt ((reindex G i).obj P) a) :
    (C.restrict i).point a x = C.point (a ≫ i) (project i a x) := by
  apply Over.OverMorphism.ext
  change x.left ≫ projection G i P ≫ C.p = (project i a x).left ≫ C.p
  rw [project_left, Category.assoc]

lemma project_act (a : T ⟶ K) (g : T ⟶ G.X) (x : Pt ((reindex G i).obj P) a) :
    project i a (groupPt G a g • x) = groupPt G (a ≫ i) g • project i a x := by
  let e := groupComparison G i
  let t : Over.mk (a ≫ i).left ⟶ (Over.map i.left).obj (Over.mk a.left) :=
    Over.homMk (𝟙 _) (by simp)
  let z : Over.mk a.left ⟶ ((P.pullback i.left).changeGroup e).X := x
  change t ≫ P.pullbackPointsEquiv i.left _ (groupPt G a g • z) = _
  rw [changeGroup_smul, pullbackPointsEquiv_smul, ModObj.comp_smul]
  suffices t ≫ baseChangePointsEquiv i.left _ _ (groupPt G a g ≫ e.inv.hom.hom) =
      groupPt G (a ≫ i) g by rw [this]; rfl
  apply group_ext (X := U)
  simp only [t, Over.comp_left, Over.homMk_left, Category.id_comp, baseChangePointsEquiv_left,
    Category.assoc, e, groupComparison, Descent.pullbackComparison_inv_fst, groupPt_left]
  exact (groupPt_left (a ≫ i) g).symm

lemma act_restrict (a : T ⟶ K) (g : T ⟶ G.X) (x : T ⟶ X) :
    (C.restrict i).act a g x = C.act (a ≫ i) g x := by
  obtain ⟨x, rfl⟩ := ((C.restrict i).point a).surjective x
  rw [act_point, point_restrict, project_act, point_restrict, act_point]

lemma send_restrict (f : P ⟶ Q) (a : T ⟶ K) (x : T ⟶ X) :
    (C.restrict i).send (B.restrict i) ((reindex G i).map f) a x = C.send B f (a ≫ i) x := by
  obtain ⟨x, rfl⟩ := ((C.restrict i).point a).surjective x
  rw [send_point, point_restrict, point_restrict, send_point]
  apply congrArg (B.point (a ≫ i))
  apply Over.OverMorphism.ext
  rw [project_left]
  change (x.left ≫ _) ≫ projection G i Q = (project i a x).left ≫ f.iso.hom.left
  rw [Category.assoc, reindex_map_projection, project_left, Category.assoc]

lemma point_comp (B : Chart X Q) (f : P ⟶ Q) (h : f.iso.hom.left ≫ B.p = C.p)
    (a : T ⟶ U) (x : Pt P a) : B.point a (x ≫ f.iso.hom) = C.point a x := by
  apply Over.OverMorphism.ext
  change (x.left ≫ f.iso.hom.left) ≫ B.p = x.left ≫ C.p
  rw [Category.assoc, h]

lemma act_eq (B : Chart X Q) (f : P ⟶ Q) (h : f.iso.hom.left ≫ B.p = C.p)
    (a : T ⟶ U) (g : T ⟶ G.X) (x : T ⟶ X) : C.act a g x = B.act a g x := by
  obtain ⟨x, rfl⟩ := (C.point a).surjective x
  rw [act_point, ← point_comp C B f h, ← point_comp C B f h a x, act_point, f.equivariant]

lemma send_eq {P' Q' : Fiber G U} (C' : Chart X P') (B' : Chart Y Q')
    (f : P ⟶ Q) (f' : P' ⟶ Q') (e : P ⟶ P') (d : Q ⟶ Q')
    (he : e.iso.hom.left ≫ C'.p = C.p) (hd : d.iso.hom.left ≫ B'.p = B.p)
    (w : f ≫ d = e ≫ f') (a : T ⟶ U) (x : T ⟶ X) : C.send B f a x = C'.send B' f' a x := by
  obtain ⟨x, rfl⟩ := (C.point a).surjective x
  rw [send_point, ← point_comp C C' e he, send_point, ← point_comp B B' d hd,
    Category.assoc, Category.assoc]
  have hw : f.iso.hom ≫ d.iso.hom = e.iso.hom ≫ f'.iso.hom :=
    congrArg (fun k : P ⟶ Q' => k.iso.hom) w
  rw [hw]

end Chart

/-- Two compatible coordinates for a torsor patch on a scheme over `S`. -/
structure Model (X : Over S) (A : Patch G i j) where
  first : Chart X A.P
  second : Chart X A.Q
  comm : A.e.iso.hom.left ≫ projection G j A.Q ≫ second.p = projection G i A.P ≫ first.p

namespace Model
variable {A B : Patch G i j} (M : Model X A) (N : Model Y B)

def canonical (L : FppfTorsor G) (i : K ⟶ U) (j : K ⟶ D) :
    Model L.X ((restrictPatch G i j).obj L) :=
  ⟨Chart.canonical L U, Chart.canonical L D, restrictPatch_e_fst i j L⟩

lemma act_eq (a : T ⟶ K) (g : T ⟶ G.X) (x : T ⟶ X) :
    M.first.act (a ≫ i) g x = M.second.act (a ≫ j) g x := by
  rw [← Chart.act_restrict, ← Chart.act_restrict]
  exact Chart.act_eq _ _ A.e M.comm a g x

lemma send_eq (f : A ⟶ B) (a : T ⟶ K) (x : T ⟶ X) :
    M.first.send N.first f.f (a ≫ i) x = M.second.send N.second f.g (a ≫ j) x := by
  rw [← Chart.send_restrict, ← Chart.send_restrict]
  exact Chart.send_eq _ _ _ _ _ _ A.e B.e M.comm N.comm f.comm a x

end Model
end Langlands.GroupScheme.FppfTorsor.Cartier
