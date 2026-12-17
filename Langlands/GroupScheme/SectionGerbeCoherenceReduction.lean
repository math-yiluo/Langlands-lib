import Langlands.GroupScheme.SectionGerbeCoherence
import Langlands.GroupScheme.SectionGerbePullback
import Langlands.GroupScheme.TorsorTwistProof

/-! # Coherence of induction on the orbit of a section -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.ActionStabilizer

open FppfTorsor
attribute [local instance] TwistBaseChange.action

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace SectionGerbeCoherence

variable {S : Scheme.{u}} {G : GroupScheme S} {Z C R : Over S} [ModObj G.X R]
  {b : SchemeAction G Z} {ε : C ⟶ Z} {s : C ⟶ R}
  (D : ∀ (X : Over C.left) (Q : Fiber (fibreGroup b ε) X),
    OrbitPresentation (sectionGroupInclusion b ε (basePoint X)) (orbitPoint s (basePoint X)) Q)
  {X Y W : Over C.left}

private abbrev induction (X : Over C.left) :
    Fiber (fibreGroup b ε) X ⥤ QuotientObject.Fiber G R ((Over.map C.hom).obj X) :=
  OrbitPresentation.inductionFunctor (D X)

private theorem frame_natural {Q L : Fiber (fibreGroup b ε) X} (a : Q ⟶ L) :
    (D X Q).j ≫ ((induction D X).map a).e.iso.hom = a.iso.hom ≫ (D X L).j :=
  ((D X Q).extend _ _ ((D X L).isFrame.precomp a)).choose_spec.1

@[reassoc] private theorem natural_left {Q L : Fiber (fibreGroup b ε) X} (a : Q ⟶ L) :
    (D X Q).j.left ≫ ((induction D X).map a).e.iso.hom.left =
      a.iso.hom.left ≫ (D X L).j.left :=
  congrArg (fun v => v.left) (frame_natural D a)

private theorem frame_ext {Q : Fiber (fibreGroup b ε) X}
    {B : QuotientObject.Fiber G R ((Over.map C.hom).obj X)}
    {a d : (induction D X).obj Q ⟶ B}
    (h : (D X Q).j.left ≫ a.e.iso.hom.left = (D X Q).j.left ≫ d.e.iso.hom.left) :
    a = d :=
  ((D X Q).extend B _ ((D X Q).isFrame.postcomp d)).unique
    (Over.OverMorphism.ext h) rfl

private theorem frame_ext_projection (f : X ⟶ Y) {Q : Fiber (fibreGroup b ε) X}
    {B : QuotientObject.Fiber G R ((Over.map C.hom).obj Y)}
    {a d : (induction D X).obj Q ⟶ (QuotientObject.reindex G R ((Over.map C.hom).map f)).obj B}
    (h : (D X Q).j.left ≫ a.e.iso.hom.left ≫ projection G ((Over.map C.hom).map f) B.P =
      (D X Q).j.left ≫ d.e.iso.hom.left ≫ projection G ((Over.map C.hom).map f) B.P) :
    a = d := by
  apply frame_ext D
  apply pullback.hom_ext
  · exact (Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)
  · exact (Over.w ((D X Q).j ≫ a.e.iso.hom)).trans (Over.w ((D X Q).j ≫ d.e.iso.hom)).symm

private def comparisonHom (f : X ⟶ Y) (Q : Fiber (fibreGroup b ε) Y) :
    (induction D X).obj ((reindex (fibreGroup b ε) f).obj Q) ⟶
      (QuotientObject.reindex G R ((Over.map C.hom).map f)).obj ((induction D Y).obj Q) :=
  ((D X ((reindex (fibreGroup b ε) f).obj Q)).extend _ _ (reindex_section_frame b ε s f (Q := Q) (A := (D Y Q).A)
    (D Y Q).isFrame)).choose

@[reassoc] private theorem comparison_projection (f : X ⟶ Y) (Q : Fiber (fibreGroup b ε) Y) :
    (D X ((reindex (fibreGroup b ε) f).obj Q)).j.left ≫
      (comparisonHom D f Q).e.iso.hom.left ≫
        projection G ((Over.map C.hom).map f) ((induction D Y).obj Q).P =
      projection (fibreGroup b ε) f Q ≫ (D Y Q).j.left := by
  have h := ((D X ((reindex (fibreGroup b ε) f).obj Q)).extend _ _ (reindex_section_frame b ε s f (Q := Q) (A := (D Y Q).A)
    (D Y Q).isFrame)).choose_spec.1
  rw [← Category.assoc]
  exact (congrArg (fun v => v.left ≫ projection G ((Over.map C.hom).map f) (D Y Q).A.P)
    h).trans (pullback.lift_fst _ _ _)

private def comparison (f : X ⟶ Y) :
    reindex (fibreGroup b ε) f ⋙ induction D X ≅
      induction D Y ⋙ QuotientObject.reindex G R ((Over.map C.hom).map f) :=
  NatIso.ofComponents (fun Q => (Groupoid.isoEquivHom _ _).symm (comparisonHom D f Q)) (by
    intro Q L a
    apply frame_ext_projection D f (B := (induction D Y).obj L)
    change (D X _).j.left ≫
        (((induction D X).map ((reindex (fibreGroup b ε) f).map a)).e.iso.hom.left ≫
          (comparisonHom D f L).e.iso.hom.left) ≫ _ =
      (D X _).j.left ≫ ((comparisonHom D f Q).e.iso.hom.left ≫
        ((reindex G ((Over.map C.hom).map f)).map ((induction D Y).map a).e).iso.hom.left) ≫ _
    rw [Category.assoc, natural_left_assoc, comparison_projection, reindex_map_projection_assoc,
      Category.assoc, reindex_map_projection, comparison_projection_assoc, natural_left])

private theorem compare_unit (X : Over C.left) (Q : Fiber (fibreGroup b ε) X) :
    (comparison D (𝟙 X)).hom.app Q ≫
      (QuotientObject.reindexId G R ((Over.map C.hom).obj X)).hom.app ((induction D X).obj Q) =
      (induction D X).map ((reindexId (fibreGroup b ε) X).hom.app Q) := by
  apply frame_ext D (Q := (reindex (fibreGroup b ε) (𝟙 X)).obj Q)
  change (D X _).j.left ≫ (comparisonHom D (𝟙 X) Q).e.iso.hom.left ≫
      (reindexIdHom G ((Over.map C.hom).obj X) ((induction D X).obj Q).P).iso.hom.left =
    (D X _).j.left ≫ ((induction D X).map (reindexIdHom (fibreGroup b ε) X Q)).e.iso.hom.left
  rw [natural_left, reindexIdHom_left, reindexIdHom_left]
  exact comparison_projection D (𝟙 X) Q

private theorem compare_comp (f : X ⟶ Y) (g : Y ⟶ W) (Q : Fiber (fibreGroup b ε) W) :
    (induction D X).map ((reindexComp (fibreGroup b ε) f g).hom.app Q) ≫
        (comparison D (f ≫ g)).hom.app Q =
      (comparison D f).hom.app ((reindex (fibreGroup b ε) g).obj Q) ≫
        (QuotientObject.reindex G R ((Over.map C.hom).map f)).map ((comparison D g).hom.app Q) ≫
        (QuotientObject.reindexComp G R ((Over.map C.hom).map f)
          ((Over.map C.hom).map g)).hom.app ((induction D W).obj Q) := by
  apply frame_ext_projection D (f ≫ g) (B := (induction D W).obj Q)
  change (D X _).j.left ≫
      (((induction D X).map (reindexCompHom (fibreGroup b ε) f g Q)).e.iso.hom.left ≫
        (comparisonHom D (f ≫ g) Q).e.iso.hom.left) ≫ _ =
    (D X _).j.left ≫
      ((comparisonHom D f ((reindex (fibreGroup b ε) g).obj Q)).e.iso.hom.left ≫
        ((reindex G ((Over.map C.hom).map f)).map (comparisonHom D g Q).e).iso.hom.left ≫
        (reindexCompHom G ((Over.map C.hom).map f) ((Over.map C.hom).map g)
          ((induction D W).obj Q).P).iso.hom.left) ≫
      projection G (((Over.map C.hom).map f) ≫ ((Over.map C.hom).map g))
        ((induction D W).obj Q).P
  have h : ((reindex G ((Over.map C.hom).map f)).map (comparisonHom D g Q).e).iso.hom.left ≫
      projection G ((Over.map C.hom).map f)
        ((reindex G ((Over.map C.hom).map g)).obj ((induction D W).obj Q).P) ≫
      projection G ((Over.map C.hom).map g) ((induction D W).obj Q).P =
    projection G ((Over.map C.hom).map f)
      ((induction D Y).obj ((reindex (fibreGroup b ε) g).obj Q)).P ≫
    (comparisonHom D g Q).e.iso.hom.left ≫
      projection G ((Over.map C.hom).map g) ((induction D W).obj Q).P :=
    reindex_map_projection_assoc G ((Over.map C.hom).map f) (comparisonHom D g Q).e _
  rw [Category.assoc, natural_left_assoc, comparison_projection, reindexComp_projection_assoc,
    Category.assoc, Category.assoc, reindexComp_projection, h,
    comparison_projection_assoc, comparison_projection]

include D in
private theorem assemble (χ : Z ⟶ C) (i : R ⟶ Z)
    (hk : ∀ X : Over C.left, IsOrbitStabilizer (sectionGroupInclusion b ε (basePoint X))
      (orbitPoint s (basePoint X)))
    (hs : ∀ X : Over C.left, Smooth ((baseChange X.hom).obj (fibreGroup b ε)).X.hom)
    (ha : ∀ (X : Over C.left) (A : QuotientObject.Fiber G R ((Over.map C.hom).obj X)),
      HasLocalFrame (orbitPoint s (basePoint X)) A ↔ OverParameter χ i (basePoint X) A) :
    Nonempty (SectionGerbeCoherence b χ ε i s) := by
  have hF (X : Over C.left) :
      IsOrbitInduction (sectionGroupInclusion b ε (basePoint X))
        (orbitPoint s (basePoint X)) (induction D X) := by
    have : Smooth ((baseChange (basePoint X).left).obj (fibreGroup b ε)).X.hom := hs X
    exact OrbitPresentation.isOrbitInduction (D X) (hk X)
  exact ⟨{
    F := induction D
    full := fun X => (hF X).1
    faithful := fun X => (hF X).2.1
    image := fun X A => ((hF X).2.2.1 A).trans (ha X A)
    j := fun X Q => (D X Q).j
    frame := fun X Q => (D X Q).isFrame
    natural := fun _ _ _ a => (frame_natural D a).symm
    compare := comparison D
    compare_frame := comparison_projection D
    unit := compare_unit D
    comp := compare_comp D }⟩

end SectionGerbeCoherence

/-- Induction via a contracted product gives the coherent neutralization. -/
theorem sectionGerbeCoherence_of_twist (twist : TwistedTorsorStatement.{u}) :
    SectionGerbeCoherenceStatement.{u} := by
  intro S G _ _ Z C R _ _ b χ ε i _ _ s p _ _ hi hχ hε hs hp
  have hsm : Smooth (sectionOrbit b ε).left := by
    rw [← hp, Over.comp_left]
    infer_instance
  have : Smooth (fibreGroup b ε).X.hom := smooth_sectionStabilizer b χ ε hχ hε hsm
  have : IsClosedImmersion (fibreInclusion b ε).hom.hom.left :=
    isClosedSubgroup_fibreInclusion b ε
  have : IsAffineHom ((baseChange C.hom).obj G).X.hom :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback G.X.hom C.hom) inferInstance
  have : IsAffineHom (fibreGroup b ε).X.hom := by
    rw [← (fibreInclusion b ε).hom.hom.w]
    infer_instance
  have hk (X : Over C.left) := isOrbitStabilizer_section b ε i s (basePoint X) hi hs
  have hD (X : Over C.left) (Q : Fiber (fibreGroup b ε) X) :
      Nonempty (OrbitPresentation (sectionGroupInclusion b ε (basePoint X))
        (orbitPoint s (basePoint X)) Q) := by
    have : IsAffineHom ((baseChange (basePoint X).left).obj (fibreGroup b ε)).X.hom :=
      isAffineHom_isStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback (fibreGroup b ε).X.hom (basePoint X).left) inferInstance
    have : IsAffineHom ((baseChange ((Over.map C.hom).obj X).hom).obj G).X.hom :=
      isAffineHom_isStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback G.X.hom ((Over.map C.hom).obj X).hom) inferInstance
    have : Smooth ((baseChange ((Over.map C.hom).obj X).hom).obj G).X.hom :=
      inferInstanceAs (Smooth (pullback.snd G.X.hom ((Over.map C.hom).obj X).hom))
    exact OrbitPresentation.nonempty_of_twist twist (hk X) Q
  exact SectionGerbeCoherence.assemble (fun X Q => (hD X Q).some) χ i hk
    (fun X => inferInstanceAs (Smooth (pullback.snd (fibreGroup b ε).X.hom X.hom)))
    (fun X A => hasLocalFrame_iff_overParameter b χ ε i s (basePoint X) A hi hs p hχ hε hp)

theorem sectionGerbeCoherence : SectionGerbeCoherenceStatement.{u} :=
  sectionGerbeCoherence_of_twist FppfTorsor.twistedTorsorStatement

end Langlands.GroupScheme.ActionStabilizer
