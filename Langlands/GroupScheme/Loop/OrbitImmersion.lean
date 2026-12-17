import Langlands.GroupScheme.Loop.MapGroup
import Langlands.GroupScheme.Loop.OrbitFibre
import Langlands.GroupScheme.Loop.DiscExtension
import Langlands.GroupScheme.Loop.RigidityProof
import Langlands.GroupScheme.Loop.FrameBaseChange

/-! # Change of group detected by sections of orbit spaces -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme.FppfTorsor

namespace Langlands.GroupScheme.Loop

variable {k : CommRingCat.{u}} {H G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
  {A B : CommAlgCat.{u} k}

private theorem section_ext {Z : Over (discSpec A).left} [IsSeparated Z.hom]
    {s t : 𝟙_ (Over (discSpec A).left) ⟶ Z}
    (e : toUnit (Over.mk (puncture A).left) ≫ s = toUnit _ ≫ t) : s = t := by
  have : IsSchemeTheoreticallyDominant (puncture A).left := puncture_dominant A
  apply Over.OverMorphism.ext
  exact ext_of_isSchemeTheoreticallyDominant Z.hom ((Over.w s).trans (Over.w t).symm)
    (puncture A).left (congrArg (fun f => f.left) e)

private theorem pulled_section_iff (f : A ⟶ B) {Z : Over (discSpec A).left}
    (z : Over.mk (puncture A).left ⟶ Z)
    (w : Over.mk (puncture B).left ⟶ (Over.pullback (discSpecMap f).left).obj Z)
    (hw : w.left ≫ pullback.fst Z.hom (discSpecMap f).left =
      (puncturedSpecMap f).left ≫ z.left) :
    (∃ s : 𝟙_ _ ⟶ (Over.pullback (discSpecMap f).left).obj Z, w = toUnit _ ≫ s) ↔
      DiscExtension z.left f := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s.left ≫ pullback.fst Z.hom (discSpecMap f).left,
      (Category.assoc _ _ _).symm.trans hw⟩
  · rintro ⟨y, hy⟩
    have : IsSchemeTheoreticallyDominant (puncture B).left := puncture_dominant B
    have : IsAffine (discSpec A).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of (PowerSeries A))))
    have h : y ≫ Z.hom = 𝟙 (discSpec B).left ≫ (discSpecMap f).left := by
      apply ext_of_isSchemeTheoreticallyDominant (terminal.from (discSpec A).left)
        (terminal.hom_ext _ _) (puncture B).left
      rw [← Category.assoc, hy, Category.assoc, Over.w, Category.id_comp, puncture_naturality]
      rfl
    refine ⟨Over.homMk (pullback.lift y _ h) (pullback.lift_snd _ _ _), ?_⟩
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change w.left ≫ _ = ((puncture B).left ≫ pullback.lift y _ h) ≫ _
      rw [hw, Category.assoc, pullback.lift_fst, hy]
    · exact (Over.w w).trans (Over.w _).symm

variable [IsAffineHom H.X.hom] [IsAffineHom G.X.hom]
  [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
  (ht : TwistedTorsorStatement.{u}) (i : H ⟶ G)

private theorem extends_of_eq {x : Framed H A} {y : Framed G A}
    (e : extendClass ht i A (Quotient.mk _ x) = Quotient.mk _ y) : Framed.Extends i x y := by
  obtain ⟨w, a, ha⟩ := Framed.extends_exists ht i x
  have h : w.Rel y := Quotient.exact ((extendClass_eq ht i (x := x) (y := w) ⟨a, ha⟩).symm.trans e)
  obtain ⟨b, hb⟩ := h
  refine ⟨⟨a.hom ≫ b.iso.hom, ?_⟩, ?_⟩
  · intro T g p
    rw [← Category.assoc, a.equivariant, b.equivariant, Category.assoc]
  · change x.frame ≫ a.hom ≫ b.iso.hom = y.frame
    rw [← Category.assoc, ha, hb]

variable [Mono i.hom.hom]

/-- Uniqueness of extension to a separated orbit space gives injectivity on framed classes. -/
theorem extendClass_injective {A : CommAlgCat.{u} k}
    (h : ∀ x : Framed G A, ∃ (Z : Over (discSpec A).left) (q : x.P.X ⟶ Z),
      IsSeparated Z.hom ∧ OrbitProjection ((baseChange (discSpec A).hom).map i) x.P q) :
    Function.Injective (extendClass ht i A) := by
  intro u v
  refine Quotient.inductionOn₂ u v ?_
  intro x x' e
  obtain ⟨y, hy⟩ := Framed.extends_exists ht i x
  obtain ⟨b, hb⟩ := extends_of_eq ht i (x := x') (y := y) (e.symm.trans (extendClass_eq ht i hy))
  obtain ⟨a, ha⟩ := hy
  obtain ⟨Z, q, hZ, hq⟩ := h y
  obtain ⟨s, hs⟩ := hq.section_of_along a
  obtain ⟨t, ht'⟩ := hq.section_of_along b
  have est : s = t := by
    apply section_ext (A := A)
    rw [← comp_toUnit_assoc x.frame s, hs, ← Category.assoc, ha,
      ← comp_toUnit_assoc x'.frame t, ht', ← Category.assoc, hb]
  subst t
  have : Mono ((baseChange (discSpec A).hom).map i).hom.hom :=
    inferInstanceAs (Mono ((Over.pullback (discSpec A).hom).map i.hom.hom))
  exact Quotient.sound (show x.Rel x' from hq.compare a b s hs ht' x.frame x'.frame (ha.trans hb.symm))

private theorem mem_range_iff_section (x : Framed G A) {Z : Over (discSpec A).left}
    {q : x.P.X ⟶ Z} (hq : OrbitProjection ((baseChange (discSpec A).hom).map i) x.P q) :
    Quotient.mk _ x ∈ Set.range (extendClass ht i A) ↔
      ∃ s : 𝟙_ _ ⟶ Z, x.frame ≫ q = toUnit _ ≫ s := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := Quotient.exists_rep y
    obtain ⟨a, ha⟩ := extends_of_eq ht i hy
    obtain ⟨s, hs⟩ := hq.section_of_along a
    exact ⟨s, by rw [← ha, Category.assoc, ← hs, comp_toUnit_assoc]⟩
  · rintro ⟨s, hs⟩
    have : Mono ((baseChange (discSpec A).hom).map i).hom.hom :=
      inferInstanceAs (Mono ((Over.pullback (discSpec A).hom).map i.hom.hom))
    obtain ⟨P, a, _, hl⟩ := hq.reduction s
    obtain ⟨p, hp⟩ := (hl _ x.frame).mp hs
    let y : Framed H A := ⟨P, p⟩
    exact ⟨Quotient.mk _ y, extendClass_eq ht i (x := y) (y := x) ⟨a, hp⟩⟩

omit [IsAffineHom H.X.hom] [IsAffineHom G.X.hom] [Flat G.X.hom]
  [LocallyOfFinitePresentation G.X.hom] [Mono i.hom.hom] in
private theorem pull_orbit (f : A ⟶ B) (x : Framed G A) {Z : Over (discSpec A).left}
    {q : x.P.X ⟶ Z} (hq : OrbitProjection ((baseChange (discSpec A).hom).map i) x.P q) :
    OrbitProjection ((baseChange (discSpec B).hom).map i) (x.map f).P
      ((Over.pullback (discSpecMap f).left).map q) :=
  (hq.pull (discSpecMap f).left).change
    (Descent.pullbackComparison (discSpec A).hom (discSpecMap f).left (discSpec B).hom
      (Over.w (discSpecMap f)) H)
    (Descent.pullbackComparison (discSpec A).hom (discSpecMap f).left (discSpec B).hom
      (Over.w (discSpecMap f)) G)
    ((baseChange (discSpec B).hom).map i)
    (Descent.pullbackComparison_naturality _ _ _ (Over.w (discSpecMap f)) i)

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem pull_frame (f : A ⟶ B) (x : Framed G A) {Z : Over (discSpec A).left}
    (q : x.P.X ⟶ Z) :
    ((x.map f).frame ≫ (Over.pullback (discSpecMap f).left).map q).left ≫
      pullback.fst Z.hom (discSpecMap f).left = (puncturedSpecMap f).left ≫ (x.frame ≫ q).left := by
  have h := TwistBaseChange.point_map (discSpecMap f).left q (W := Over.mk (puncture B).left)
    (x.map f).frame
  have e := h.trans ((congrArg (· ≫ q) (Framed.point_frame f x)).trans (Category.assoc _ _ _))
  exact congrArg (fun g => g.left) e

/-- Over every coefficient change, membership in the image is extension of the
punctured point obtained by projecting the original frame. -/
theorem mem_range_extendClass_map_iff {A B : CommAlgCat.{u} k} (f : A ⟶ B)
    (x : Framed G A) {Z : Over (discSpec A).left} {q : x.P.X ⟶ Z}
    (hq : OrbitProjection ((baseChange (discSpec A).hom).map i) x.P q) :
    mapGrassmannian G f (Quotient.mk _ x) ∈ Set.range (extendClass ht i B) ↔
      DiscExtension (x.frame.left ≫ q.left) f := by
  exact (mem_range_iff_section ht i (x.map f) (pull_orbit i f x hq)).trans
    (pulled_section_iff f (x.frame ≫ q) ((x.map f).frame ≫ (Over.pullback (discSpecMap f).left).map q)
      (pull_frame f x q))

end Langlands.GroupScheme.Loop
