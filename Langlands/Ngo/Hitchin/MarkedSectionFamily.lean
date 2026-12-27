import Langlands.Ngo.Hitchin.FramedDescentMaps
import Langlands.Ngo.Hitchin.FramedClasses

/-! # Sections of a torsor with prescribed value at a mark -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

/-- A section defining a trivialization preserves the unit frame exactly
when its value at the mark is the specified frame. -/
theorem FramedTorsor.unit_hom_iff {S : Scheme.{u}} {H : GroupScheme S}
    [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] {M : Over S} (P : FramedTorsor H M) :
    Nonempty (unit H M ⟶ P) ↔
      ∃ s : Over.mk (𝟙 S) ⟶ P.torsor.X, toUnit M ≫ s = P.frame := by
  constructor
  · rintro ⟨f⟩
    refine ⟨P.torsor.sectionOfHom f.torsorMap, ?_⟩
    have h := P.torsor.comp_hom f.torsorMap (1 : M ⟶ H.X)
    rw [one_smul] at h
    exact h.symm.trans f.comm
  · rintro ⟨s, hs⟩
    refine ⟨⟨P.torsor.ofSection s, ?_⟩⟩
    exact (P.torsor.comp_ofSection s (1 : M ⟶ H.X)).trans (by rw [one_smul, hs])

namespace MarkedTests

variable {B S : Scheme.{u}} (D : MarkedTests B S) {U T : Over B}

/-- A section of a torsor after change of parameter, written as a map to
its original total space, with the given value on the mark. -/
def HasFramedSection (P : D.Framed U) (t : T ⟶ U) : Prop :=
  ∃ s : (D.L.obj T).left ⟶ P.torsor.X.left,
    s ≫ P.torsor.X.hom = (D.L.map t).left ∧ D.m T ≫ s = t.left ≫ P.frame.left

/-- This condition detects the trivial class of the restricted framed torsor. -/
theorem hasFramedSection_iff (P : D.Framed U) (t : T ⟶ U)
    [Flat ((GroupScheme.baseChange (D.L.obj T).hom).obj D.G).X.hom]
    [LocallyOfFinitePresentation ((GroupScheme.baseChange (D.L.obj T).hom).obj D.G).X.hom] :
    D.HasFramedSection P t ↔ Nonempty (FramedTorsor.unit _ _ ⟶ D.restrict t P) := by
  rw [FramedTorsor.unit_hom_iff]
  let g := D.L.map t
  let I := Over.mk (𝟙 (D.L.obj T).left)
  let e := P.torsor.pullbackPointsEquiv g.left I
  have hm : (toUnit (Over.mk (D.m T))).left = D.m T := by simp
  have eq (s : I ⟶ (D.restrict t P).torsor.X) :
      toUnit (Over.mk (D.m T)) ≫ s = (D.restrict t P).frame ↔
        D.m T ≫ (e s).left = t.left ≫ P.frame.left := by
    rw [← D.restrict_projection t P]
    constructor
    · intro h
      rw [← h, Over.comp_left, hm, Category.assoc]
      rfl
    · intro h
      apply FramedTorsor.frame_ext D.G g
      rw [Over.comp_left, hm, Category.assoc]
      exact h
  constructor
  · rintro ⟨s, hs, h⟩
    let y : (Over.map g.left).obj I ⟶ P.torsor.X :=
      Over.homMk s (by simpa [I, g] using hs)
    refine ⟨e.symm y, (eq _).mpr ?_⟩
    rw [e.apply_symm_apply]
    exact h
  · rintro ⟨s, h⟩
    exact ⟨(e s).left, by simp [I, g], (eq s).mp h⟩

/-- A quasi-compact family of ordinary sections covering all sections on
all tests. There is no uniqueness condition on a parameter for a section. -/
structure SectionFamily (Q : Over (D.L.obj U).left) where
  parameter : Over B
  p : parameter ⟶ U
  qc : QuasiCompact p.left
  sectionMap : (D.L.obj parameter).left ⟶ Q.left
  comm : sectionMap ≫ Q.hom = (D.L.map p).left
  lifts {V : Over B} (v : V ⟶ U) (s : (D.L.obj V).left ⟶ Q.left)
    (hs : s ≫ Q.hom = (D.L.map v).left) :
    ∃ w : V ⟶ parameter, w ≫ p = v ∧ (D.L.map w).left ≫ sectionMap = s

/-- Imposing the marked value is a closed equalizer in the family of
ordinary sections. Its image on test schemes consists of the parameters
admitting a framed section. -/
theorem SectionFamily.framed {P : D.Framed U} [IsSeparated P.torsor.X.hom]
    (F : D.SectionFamily (U := U) P.torsor.X) :
    ∃ (E : Over B) (i : E ⟶ U), QuasiCompact i.left ∧
      ∀ {V : Over B} (v : V ⟶ U), (∃ w : V ⟶ E, w ≫ i = v) ↔ D.HasFramedSection P v := by
  let Y := F.parameter
  let b := F.p.left ≫ D.m U
  let f : Over.mk b ⟶ P.torsor.X := Over.homMk (D.m Y ≫ F.sectionMap)
    (by rw [Category.assoc, F.comm]; exact (D.natural F.p).symm)
  let g : Over.mk b ⟶ P.torsor.X := Over.homMk (F.p.left ≫ P.frame.left)
    (by rw [Category.assoc, Over.w]; rfl)
  let j := equalizer.ι f g
  let E : Over B := Over.mk (j.left ≫ Y.hom)
  let q : E ⟶ Y := Over.homMk j.left rfl
  have hj : QuasiCompact j.left := by unfold j; infer_instance
  have hp := F.qc
  refine ⟨E, q ≫ F.p, inferInstanceAs (QuasiCompact (j.left ≫ F.p.left)), ?_⟩
  intro V v
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨(D.L.map (w ≫ q)).left ≫ F.sectionMap, ?_, ?_⟩
    · rw [Category.assoc, F.comm, ← Category.assoc w q, Functor.map_comp D.L (w ≫ q),
        Over.comp_left]
    · have hw : q.left ≫ D.m Y ≫ F.sectionMap = q.left ≫ F.p.left ≫ P.frame.left :=
        congrArg (fun z => z.left) (equalizer.condition f g)
      rw [← Category.assoc, ← D.natural]
      simp only [Over.comp_left, Category.assoc, hw]
  · rintro ⟨s, hs, h⟩
    obtain ⟨w, rfl, hw⟩ := F.lifts v s hs
    let u : Over.mk (w.left ≫ b) ⟶ Over.mk b := Over.homMk w.left rfl
    have hu : u ≫ f = u ≫ g := by
      apply Over.OverMorphism.ext
      change w.left ≫ D.m Y ≫ F.sectionMap = w.left ≫ F.p.left ≫ P.frame.left
      rw [← Category.assoc, D.natural, Category.assoc, hw, h, Over.comp_left, Category.assoc]
    let l := equalizer.lift u hu
    have hl : l.left ≫ j.left = w.left :=
      congrArg (fun z => z.left) (equalizer.lift_ι u hu)
    let a : V ⟶ E := Over.homMk l.left
      (by change _ ≫ j.left ≫ Y.hom = _; rw [← Category.assoc, hl, Over.w])
    exact ⟨a, by rw [← Category.assoc, show a ≫ q = w from Over.OverMorphism.ext hl]⟩

/-- If a monomorphism detects the existence of framed sections, it is a
retract over the chart of the quasi-compact family cut out above. -/
theorem SectionFamily.quasiCompact {P : D.Framed U} [IsSeparated P.torsor.X.hom]
    (F : D.SectionFamily (U := U) P.torsor.X) {Z : Over B} (i : Z ⟶ U) [Mono i]
    (hi : ∀ {V : Over B} (v : V ⟶ U), (∃ w : V ⟶ Z, w ≫ i = v) ↔ D.HasFramedSection P v) :
    QuasiCompact i.left := by
  obtain ⟨E, j, hj, h⟩ := F.framed D
  obtain ⟨r, hr⟩ := (hi j).mpr ((h j).mp ⟨𝟙 _, Category.id_comp _⟩)
  obtain ⟨s, hs⟩ := (h i).mpr ((hi i).mp ⟨𝟙 _, Category.id_comp _⟩)
  have hsr : s ≫ r = 𝟙 _ := (cancel_mono i).mp (by rw [Category.assoc, hr, hs, Category.id_comp])
  constructor
  intro W ho hc
  have he : r.left '' (j.left ⁻¹' W) = i.left ⁻¹' W := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      change i.left (r.left y) ∈ W
      rwa [← Scheme.Hom.comp_apply, ← Over.comp_left, hr]
    · intro hz
      refine ⟨s.left z, ?_, ?_⟩
      · change j.left (s.left z) ∈ W
        rwa [← Scheme.Hom.comp_apply, ← Over.comp_left, hs]
      · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hsr, Over.id_left]
        rfl
  rw [← he]
  exact (hj.isCompact_preimage W ho hc).image r.left.continuous

end MarkedTests
end Langlands.Ngo.Hitchin
