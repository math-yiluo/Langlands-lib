import Langlands.GroupScheme.Loop.Grassmannian
import Langlands.GroupScheme.Loop.FrameBaseChange
import Langlands.GroupScheme.TorsorSectionBaseChange
import Mathlib.CategoryTheory.Subfunctor.Basic

/-! # The section condition on the affine Grassmannian -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

open FppfTorsor

variable {k : CommRingCat.{u}} {A B : CommAlgCat.{u} k}

/-- A space with action over the disc, a reference section and a regular open.
For an affine Springer fibre the intended space is the characteristic fibre and
the reference section is the Kostant point. -/
structure SpringerDatum (G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))) where
  V : Over (Spec (CommRingCat.of (PowerSeries k)))
  [action : ModObj G.X V]
  gamma : 𝟙_ _ ⟶ V
  regular : V.left.Opens

attribute [instance] SpringerDatum.action

namespace SpringerDatum

variable {G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))} (D : SpringerDatum G)

/-- Sections on the disc with prescribed value at the frame on the puncture. -/
def Sections (x : Framed G A) :=
  {s : x.P.SectionMap D.V // SectionMap.value s x.frame = toUnit _ ≫ D.gamma}

namespace Sections

variable {D} {x y : Framed G A}

/-- Restriction on the image of the section, tested on the torsor. -/
def LiesIn (s : D.Sections x) (U : Set D.V.left) : Prop :=
  ∀ p, SectionMap.projection s.val p ∈ U

def transport (s : D.Sections x) (e : y.P ⟶ x.P) (he : y.frame ≫ e.iso.hom = x.frame) :
    D.Sections y := by
  refine ⟨SectionMap.transport s.val e, ?_⟩
  rw [SectionMap.value_transport, he, s.property]

theorem LiesIn.transport {s : D.Sections x} {U : Set D.V.left} (hs : s.LiesIn U)
    (e : y.P ⟶ x.P) (he : y.frame ≫ e.iso.hom = x.frame) :
    (s.transport e he).LiesIn U := by
  intro p
  change SectionMap.projection (SectionMap.transport s.val e) p ∈ U
  rw [SectionMap.projection_transport, Scheme.Hom.comp_apply]
  exact hs _

def map (s : D.Sections x) (f : A ⟶ B) : D.Sections (x.map f) := by
  refine ⟨SectionMap.pull s.val (discSpecMap f).left (discSpec B).hom
    (Over.w (discSpecMap f)), ?_⟩
  refine (SectionMap.value_pull _ _ _ _ (x.map f).frame).trans ?_
  rw [Framed.point_frame, SectionMap.value_comp, s.property,
    comp_toUnit_assoc, comp_toUnit_assoc]

theorem LiesIn.map {s : D.Sections x} {U : Set D.V.left} (hs : s.LiesIn U)
    (f : A ⟶ B) : (s.map f).LiesIn U := by
  intro p
  change SectionMap.projection (SectionMap.pull s.val (discSpecMap f).left (discSpec B).hom
    (Over.w (discSpecMap f))) p ∈ U
  rw [SectionMap.projection_pull]
  exact hs (Limits.pullback.fst x.P.X.hom (discSpecMap f).left p)

end Sections

/-- Classes admitting a section of the prescribed kind with image in `U`. -/
def locus (U : Set D.V.left) : Subfunctor (grassmannian G) where
  obj A := {z | ∃ (x : Framed G A) (s : D.Sections x), Quotient.mk _ x = z ∧ s.LiesIn U}
  map f := by
    rintro _ ⟨x, s, rfl, hs⟩
    exact ⟨x.map f, s.map f, rfl, hs.map f⟩

theorem mem_locus_iff (U : Set D.V.left) (x : Framed G A) :
    Quotient.mk _ x ∈ (D.locus U).obj A ↔ ∃ s : D.Sections x, s.LiesIn U := by
  constructor
  · rintro ⟨y, s, h, hs⟩
    obtain ⟨e, he⟩ := (show x.Rel y from Quotient.exact h.symm)
    exact ⟨s.transport e he, hs.transport e he⟩
  · rintro ⟨s, hs⟩
    exact ⟨x, s, rfl, hs⟩

/-- The section locus in the affine Grassmannian. -/
abbrev fibre := D.locus Set.univ

/-- The part where the section takes values in the regular open. -/
abbrev regularPart := D.locus D.regular

theorem mem_fibre_iff (x : Framed G A) :
    Quotient.mk _ x ∈ D.fibre.obj A ↔ Nonempty (D.Sections x) := by
  rw [fibre, D.mem_locus_iff]
  exact ⟨fun ⟨s, _⟩ => ⟨s⟩, fun ⟨s⟩ => ⟨s, fun _ => Set.mem_univ _⟩⟩

theorem regular_le : D.regularPart ≤ D.fibre := by
  rintro A _ ⟨x, s, rfl, _⟩
  exact (D.mem_fibre_iff x).mpr ⟨s⟩

/-- The regular locus inside the fibre. -/
def regularInclusion : D.regularPart.toFunctor ⟶ D.fibre.toFunctor :=
  Subfunctor.homOfLe D.regular_le

end SpringerDatum

end Langlands.GroupScheme.Loop
