import Langlands.Ngo.Hitchin.DiscPoint
import Langlands.GroupScheme.TorsorQuotientChartProof

/-! # Puncture frames classify the transitions of modifications -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscFrames
open TwistBaseChange

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

attribute [local instance] TwistBaseChange.action

variable {S : Scheme.{u}} {G : GroupScheme S} {Z : Over S} [ModObj G.X Z]
  {U D K : Over S} (i : K ⟶ U) (j : K ⟶ D)

/-- A section of a restricted torsor is a point over the restricting map. -/
def restrictionPoint (P : Fiber G D) :
    (Over.mk (𝟙 K.left) ⟶ ((reindex G j).obj P).X) ≃ (Over.mk j.left ⟶ P.X) where
  toFun t := Over.homMk (t.left ≫ FppfTorsor.projection G j P) (by
    change (t.left ≫ Limits.pullback.fst P.X.hom j.left) ≫ P.X.hom = j.left
    rw [Category.assoc, Limits.pullback.condition, ← Category.assoc]
    exact (congrArg (· ≫ j.left) (Over.w t)).trans (Category.id_comp j.left))
  invFun := punctureLift j (I := P)
  left_inv t := by
    apply Over.OverMorphism.ext
    apply Limits.pullback.hom_ext
    · exact punctureLift_fst j (I := P) _
    · exact (Over.w _).trans (Over.w t).symm
  right_inv t := Over.OverMorphism.ext (punctureLift_fst j (I := P) t)

variable [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
local instance : Flat ((baseChange K.hom).obj G).X.hom :=
  inferInstanceAs (Flat (Limits.pullback.snd G.X.hom K.hom))
local instance : LocallyOfFinitePresentation ((baseChange K.hom).obj G).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (Limits.pullback.snd G.X.hom K.hom))

variable {I : Fiber G U} (P : Fiber G D) (p : Over.mk i.left ⟶ I.X)

/-- Classify transitions by their value on the chosen point of the open torsor. -/
def transitionEquiv :
    ((reindex G i).obj I ⟶ (reindex G j).obj P) ≃ (Over.mk j.left ⟶ P.X) :=
  let x := punctureLift i (I := I) p
  let g := ((reindex G i).obj I).ofSection x
  (asIso g).symm.homFromEquiv.trans
    (((reindex G j).obj P).trivializationEquiv.trans (restrictionPoint j P))

lemma transitionEquiv_apply (f : (reindex G i).obj I ⟶ (reindex G j).obj P) :
    transitionEquiv i j (I := I) P p f = through i j f p := by
  let x := punctureLift i (I := I) p
  let Q := (reindex G i).obj I
  change restrictionPoint j P ((1 : Over.mk (𝟙 K.left) ⟶ ((baseChange K.hom).obj G).X) ≫
      (Q.ofSection x).iso.hom ≫ f.iso.hom) = restrictionPoint j P (x ≫ f.iso.hom)
  rw [← Category.assoc]
  exact congrArg (fun y => restrictionPoint j P (y ≫ f.iso.hom))
    (Q.trivializationEquiv.right_inv x)

variable {A : QuotientObject.Fiber G Z U} (B : QuotientObject.Fiber G Z D)
  (s : Over.mk i.left ⟶ A.P.X)

/-- The condition for a disc frame to match the reference field. -/
def Matches (t : Over.mk j.left ⟶ B.P.X) : Prop :=
  point D.hom Z _ (t ≫ B.a.hom) = changeLeg i j ≫ point U.hom Z _ (s ≫ A.a.hom)

omit [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private lemma matches_iff (t : Over.mk (𝟙 K.left) ⟶ ((reindex G j).obj B.P).X) :
    t ≫ (QuotientObject.restrict G Z j B).a.hom =
      punctureLift i (I := A.P) s ≫ (QuotientObject.restrict G Z i A).a.hom ↔
      Matches i j (A := A) B s (restrictionPoint j B.P t) := by
  rw [← (point K.hom Z _).injective.eq_iff]
  have aux : ∀ {T : Over K.left} {W : Over S} (a b : T ⟶ (Over.pullback K.hom).obj W),
      point K.hom W _ a = point K.hom W _ b ↔
        a.left ≫ Limits.pullback.fst W.hom K.hom = b.left ≫ Limits.pullback.fst W.hom K.hom :=
    fun _ _ => ⟨fun h => congrArg (fun z => z.left) h, fun h => Over.OverMorphism.ext h⟩
  rw [aux, Over.comp_left, Over.comp_left, Category.assoc, Category.assoc,
    QuotientObject.restrict_fst, QuotientObject.restrict_fst, punctureLift_fst_assoc]
  have eq : ∀ {T W : Over S} (a b : T ⟶ W), a = b ↔ a.left = b.left :=
    fun _ _ => ⟨fun h => congrArg (fun z => z.left) h, fun h => Over.OverMorphism.ext h⟩
  unfold Matches
  rw [eq]
  change _ ↔ ((t.left ≫ FppfTorsor.projection G j B.P) ≫ B.a.hom.left) ≫
    Limits.pullback.fst Z.hom D.hom = 𝟙 K.left ≫ (s.left ≫ A.a.hom.left) ≫
    Limits.pullback.fst Z.hom U.hom
  simp only [Category.assoc, Category.id_comp]

/-- A field-preserving transition amounts to a frame with matching value. -/
def pairTransitionEquiv :
    ((QuotientObject.reindex G Z i).obj A ⟶ (QuotientObject.reindex G Z j).obj B) ≃
      {t : Over.mk j.left ⟶ B.P.X // Matches i j (A := A) B s t} :=
  (Groupoid.isoEquivHom _ _).symm.trans <|
    (QuotientObject.sectionIsoEquiv (QuotientObject.restrict G Z i A)
      (QuotientObject.restrict G Z j B) (punctureLift i (I := A.P) s)).trans
      (Equiv.subtypeEquiv (restrictionPoint j B.P) (matches_iff i j (A := A) B s))

lemma pairTransitionEquiv_apply
    (f : (QuotientObject.reindex G Z i).obj A ⟶ (QuotientObject.reindex G Z j).obj B) :
    (pairTransitionEquiv i j (A := A) B s f).val = through i j (I := A.P) (P := B.P) f.e s :=
  congrArg (restrictionPoint j B.P) (QuotientObject.sectionIsoEquiv_val
    (QuotientObject.restrict G Z i A) (QuotientObject.restrict G Z j B)
    (punctureLift i (I := A.P) s) ((Groupoid.isoEquivHom _ _).symm f))

end Langlands.Ngo.Hitchin.DiscFrames
