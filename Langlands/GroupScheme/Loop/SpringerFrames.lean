import Langlands.GroupScheme.Loop.Springer
import Langlands.GroupScheme.Loop.MapGroup
import Langlands.GroupScheme.Loop.IntegralAction
import Langlands.GroupScheme.OrbitFrameTorsor
import Langlands.GroupScheme.OrbitGerbe

/-! # Framed reductions of Springer sections -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop.SpringerDatum

open FppfTorsor TwistBaseChange

variable {k : CommRingCat.{u}} {A : CommAlgCat.{u} k}
  {J G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
  {D : SpringerDatum G} {θ : J ⟶ G} {x : Framed G A}

namespace Sections

local instance frameAction {S T : Scheme.{u}} {H : GroupScheme S}
    {b : T ⟶ S} {Y : Over S} [ModObj H.X Y] :
    ModObj ((baseChange b).obj H).X ((Over.pullback b).obj Y) :=
  TwistBaseChange.action b H Y

/-- A torsor point in whose coordinates the section is the reference point. -/
def IsReferenceFrame (s : D.Sections x) {W : Over (discSpec A).left} (p : W ⟶ x.P.X) : Prop :=
  SectionMap.value s.val p = toUnit _ ≫ D.gamma

/-- The section can be brought to the reference point fppf locally on the disc. -/
def HasLocalReferenceFrame (s : D.Sections x) : Prop :=
  ∃ W : Over (discSpec A).left, Flat W.hom ∧ LocallyOfFinitePresentation W.hom ∧
    Surjective W.hom ∧ ∃ p : W ⟶ x.P.X, s.IsReferenceFrame p

/-- The constant comparison map in the frame equation. -/
def referenceValue (D : SpringerDatum G) (x : Framed G A) :
    x.P.X ⟶ (Over.pullback (discSpec A).hom).obj D.V :=
  (point (discSpec A).hom D.V x.P.X).symm (toUnit _ ≫ D.gamma)

variable (s : D.Sections x)

theorem isReferenceFrame_iff {W : Over (discSpec A).left} (p : W ⟶ x.P.X) :
    s.IsReferenceFrame p ↔ p ≫ s.val.hom = p ≫ referenceValue D x := by
  rw [← (point (discSpec A).hom D.V W).injective.eq_iff]
  unfold IsReferenceFrame SectionMap.value referenceValue
  rw [(Over.mapPullbackAdj (discSpec A).hom).homEquiv_naturality_left_symm p
    ((point (discSpec A).hom D.V x.P.X).symm _), Equiv.apply_symm_apply, comp_toUnit_assoc]

private theorem smul_iff (hθ : IsOrbitStabilizer θ D.gamma)
    {W : Over (discSpec A).left} (p : W ⟶ x.P.X) (hp : s.IsReferenceFrame p)
    (g : W ⟶ (discGroup G A).X) :
    s.IsReferenceFrame (g • p) ↔
      ∃ h : W ⟶ (discGroup J A).X, h ≫ ((baseChange (discSpec A).hom).map θ).hom.hom = g := by
  unfold IsReferenceFrame at hp ⊢
  rw [SectionMap.value_smul, hp, hθ.2]
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨(point (discSpec A).hom J.X W).symm h, ?_⟩
    apply (point (discSpec A).hom G.X W).injective
    erw [point_map (discSpec A).hom θ.hom.hom, Equiv.apply_symm_apply, hh]
  · rintro ⟨h, rfl⟩
    exact ⟨point (discSpec A).hom J.X W h, (point_map _ θ.hom.hom h).symm⟩

private theorem frame_transitive (hθ : IsOrbitStabilizer θ D.gamma)
    {W : Over (discSpec A).left} (p q : W ⟶ x.P.X)
    (hp : s.IsReferenceFrame p) (hq : s.IsReferenceFrame q) :
    ∃! h : W ⟶ (discGroup J A).X, (h ≫ ((baseChange (discSpec A).hom).map θ).hom.hom) • p = q := by
  obtain ⟨g, hg, hu⟩ := x.P.simplyTransitive p q
  obtain ⟨h, hh⟩ := (s.smul_iff hθ p hp g).mp (hg.symm ▸ hq)
  refine ⟨h, by dsimp only; rw [hh, hg], ?_⟩
  intro j hj
  have : Mono θ.hom.hom := hθ.1
  apply (cancel_mono ((Over.pullback (discSpec A).hom).map θ.hom.hom)).mp
  exact (hu _ hj).trans hh.symm

/-- The scheme of reference frames is a torsor for the stabilizer. -/
theorem frameBundle [Smooth J.X.hom] (H : OrbitFrameTorsorStatement.{u})
    (hθ : IsOrbitStabilizer θ D.gamma) (hs : s.HasLocalReferenceFrame) :
    ∃ B : FrameBundle ((baseChange (discSpec A).hom).map θ) x.P s.val.hom
      (referenceValue D x), Smooth B.Q.X.hom := by
  have : Smooth (discGroup J A).X.hom := by
    change Smooth (Limits.pullback.snd J.X.hom (discSpec A).hom)
    infer_instance
  apply H
  · obtain ⟨W, hf, hl, hu, p, hp⟩ := hs
    exact ⟨W, hf, hl, hu, p, (s.isReferenceFrame_iff p).mp hp⟩
  · intro W p hp h
    exact (s.isReferenceFrame_iff _).mp
      ((s.smul_iff hθ p ((s.isReferenceFrame_iff p).mpr hp) _).mpr ⟨h, rfl⟩)
  · intro W p q hp hq
    exact s.frame_transitive hθ p q ((s.isReferenceFrame_iff p).mpr hp)
      ((s.isReferenceFrame_iff q).mpr hq)

/-- A reduction preserving the punctured frame lands in the frame equation
over the entire disc. -/
theorem isReferenceFrame_of_along [IsSeparated D.V.hom] (hθ : IsOrbitStabilizer θ D.gamma)
    {p : Framed J A} (i : Along ((baseChange (discSpec A).hom).map θ) p.P x.P)
    (hi : p.frame ≫ i.hom = x.frame) : s.IsReferenceFrame i.hom := by
  have : Flat p.P.X.hom := p.P.flat
  have : IsSeparated ((Over.pullback (discSpec A).hom).obj D.V).hom :=
    inferInstanceAs (IsSeparated (Limits.pullback.snd D.V.hom (discSpec A).hom))
  rw [s.isReferenceFrame_iff]
  apply Framed.ext_on_puncture
  intro W t q
  rw [← Category.assoc, ← Category.assoc, ← s.isReferenceFrame_iff]
  obtain ⟨h, hh, -⟩ := p.P.simplyTransitive (t ≫ p.frame) q
  rw [← hh, i.equivariant, Category.assoc, hi]
  have ht : s.IsReferenceFrame (t ≫ x.frame) := by
    unfold IsReferenceFrame
    rw [SectionMap.value_comp, s.property, comp_toUnit_assoc]
  exact (s.smul_iff hθ _ ht _).mpr ⟨h, rfl⟩

variable [Smooth J.X.hom] [IsSeparated D.V.hom]

private theorem rel_of_frameBundle (hθ : IsOrbitStabilizer θ D.gamma)
    (B : FrameBundle ((baseChange (discSpec A).hom).map θ) x.P s.val.hom (referenceValue D x))
    (t : Over.mk (puncture A).left ⟶ B.Q.X) (ht : t ≫ B.j = x.frame)
    {p : Framed J A} (hp : Framed.Extends θ p x) :
    p.Rel ⟨B.Q, t⟩ := by
  obtain ⟨i, hi⟩ := hp
  obtain ⟨r, hr⟩ := B.lift i.hom
    ((s.isReferenceFrame_iff _).mp (s.isReferenceFrame_of_along hθ i hi))
  let f : Along (𝟙 (discGroup J A)) p.P B.Q := {
    hom := r
    equivariant := by
      intro W h u
      change (h • u) ≫ r = (h ≫ 𝟙 _) • (u ≫ r)
      apply (cancel_mono B.j).mp
      rw [Category.comp_id, Category.assoc, hr, B.equivariant, Category.assoc, hr, i.equivariant]
  }
  obtain ⟨e, he⟩ := (Along.id p.P).compare f (𝟙 _)
  change 𝟙 p.P.X ≫ e.iso.hom = 𝟙 p.P.X ≫ r at he
  rw [Category.id_comp, Category.id_comp] at he
  refine ⟨e, ?_⟩
  change p.frame ≫ e.iso.hom = t
  apply (cancel_mono B.j).mp
  rw [he, Category.assoc, hr, ht, hi]

/-- The reference frames determine a unique framed stabilizer torsor class
mapping to the given framed torsor. -/
theorem unique_reduction (H : OrbitFrameTorsorStatement.{u})
    (hθ : IsOrbitStabilizer θ D.gamma) (hs : s.HasLocalReferenceFrame) :
    ∃ q : Framed J A, Framed.Extends θ q x ∧
      ∀ p : Framed J A, Framed.Extends θ p x → p.Rel q := by
  obtain ⟨B, -⟩ := s.frameBundle H hθ hs
  obtain ⟨t, ht⟩ := B.lift x.frame ((s.isReferenceFrame_iff _).mp s.property)
  exact ⟨⟨B.Q, t⟩, ⟨⟨B.j, B.equivariant⟩, ht⟩,
    fun _ hp => s.rel_of_frameBundle hθ B t ht hp⟩

end Sections
end Langlands.GroupScheme.Loop.SpringerDatum
