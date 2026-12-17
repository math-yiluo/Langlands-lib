import Langlands.GroupScheme.TorsorQuotientChart
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.CategoryTheory.Action

/-! # The action groupoid and the geometric points of a quotient -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.FppfTorsor

section Geometric

variable {K : Type u} [Field K] [IsAlgClosed K]
  {G : GroupScheme (Spec (CommRingCat.of K))}

/-- Every fppf torsor over an algebraically closed field admits a section. -/
theorem geometric_section (P : FppfTorsor G) : Nonempty (𝟙_ _ ⟶ P.X) := by
  have := LocallyOfFiniteType.jacobsonSpace P.X.hom
  obtain ⟨x, _⟩ := P.surjective.surj (IsLocalRing.closedPoint K)
  obtain ⟨y, _, hy⟩ := nonempty_inter_closedPoints
    (Set.nonempty_of_mem (Set.mem_univ x)) isOpen_univ.isLocallyClosed
  exact ⟨Over.homMk (pointOfClosedPoint P.X.hom y hy) (pointOfClosedPoint_comp _ _ _)⟩

end Geometric

namespace QuotientObject

variable {S : Scheme.{u}} (G : GroupScheme S) (Z : Over S) [ModObj G.X Z]

/-- The action groupoid of sections over the base. -/
abbrev Sections := ActionCategory (𝟙_ (Over S) ⟶ G.X) (𝟙_ (Over S) ⟶ Z)

abbrev scalar {x y : Sections G Z} (f : x ⟶ y) : 𝟙_ (Over S) ⟶ G.X := f.hom

variable [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

/-- A scalar carrying `x` to `y` gives right translation by its inverse
between the two left torsors. -/
def orbitArrows (x y : Sections G Z) :
    (x ⟶ y) ≃ (orbit G x.back ⟶ orbit G y.back) :=
  Equiv.trans (β := {g : 𝟙_ (Over S) ⟶ G.X // g ≫ (orbit G y.back).a.hom = x.back})
    { toFun := fun f => ⟨(scalar G Z f)⁻¹, by
        have hf : scalar G Z f • x.back = y.back := f.map_val
        rw [comp_orbit, toUnit_unit, Category.id_comp, ← hf, inv_smul_smul]⟩
      invFun := fun g => Functor.Elements.homMk (show 𝟙_ (Over S) ⟶ G.X from g.val⁻¹) (by
        change g.val⁻¹ • x.back = y.back
        have hg := g.property
        rw [comp_orbit, toUnit_unit, Category.id_comp] at hg
        exact (congrArg (g.val⁻¹ • ·) hg.symm).trans (inv_smul_smul _ _))
      left_inv := fun f => Functor.Elements.hom_ext (inv_inv (scalar G Z f))
      right_inv := fun g => Subtype.ext (inv_inv g.val) }
    (orbitHomEquiv G x.back (orbit G y.back)).symm

lemma orbitArrows_apply {x y : Sections G Z} (f : x ⟶ y)
    {W : Over S} (g : W ⟶ G.X) :
    g ≫ (orbitArrows G Z x y f).e.iso.hom = g * (toUnit W ≫ f.hom⁻¹) :=
  (orbit G y.back).P.comp_ofSection
    (show 𝟙_ (Over S) ⟶ G.X from (scalar G Z f)⁻¹) g

/-- The orbit pair functor from the groupoid of sections. -/
def fromAction : Sections G Z ⥤ QuotientObject G Z where
  obj x := orbit G x.back
  map {x y} f := orbitArrows G Z x y f
  map_id x := by
    apply Hom.ext
    apply FppfTorsor.Hom.ext
    apply Iso.ext
    have h := orbitArrows_apply G Z (𝟙 x) (𝟙 G.X)
    rw [Category.id_comp, ActionCategory.id_hom, inv_one, MonObj.comp_one, mul_one] at h
    exact h
  map_comp {x y z} f g := by
    apply Hom.ext
    apply FppfTorsor.Hom.ext
    apply Iso.ext
    change (orbitArrows G Z x z (f ≫ g)).e.iso.hom =
      (orbitArrows G Z x y f).e.iso.hom ≫ (orbitArrows G Z y z g).e.iso.hom
    have h := orbitArrows_apply G Z (f ≫ g) (𝟙 G.X)
    have hf := orbitArrows_apply G Z f (𝟙 G.X)
    rw [Category.id_comp] at h hf
    rw [h, orbitArrows_apply, hf, ActionCategory.comp_hom, mul_inv_rev,
      MonObj.comp_mul, mul_assoc]
    rfl

/-- All isomorphisms between orbit pairs are accounted for by scalars. -/
def fromActionFullyFaithful : (fromAction G Z).FullyFaithful where
  preimage {x y} := (orbitArrows G Z x y).symm
  map_preimage {x y} := (orbitArrows G Z x y).apply_symm_apply
  preimage_map {x y} := (orbitArrows G Z x y).symm_apply_apply

instance : (fromAction G Z).Full := (fromActionFullyFaithful G Z).full
instance : (fromAction G Z).Faithful := (fromActionFullyFaithful G Z).faithful

lemma mem_essImage_iff (Q : QuotientObject G Z) :
    (fromAction G Z).essImage Q ↔ Nonempty (𝟙_ _ ⟶ Q.P.X) := by
  constructor
  · rintro ⟨x, ⟨e⟩⟩
    exact ⟨(orbitHomEquiv G x.back Q e.hom).val⟩
  · rintro ⟨s⟩
    exact ⟨(s ≫ Q.a.hom : 𝟙_ _ ⟶ Z), ⟨asIso ((orbitHomEquiv G _ Q).symm ⟨s, rfl⟩)⟩⟩

section Geometric

variable {K : Type u} [Field K] [IsAlgClosed K]
  (H : GroupScheme (Spec (CommRingCat.of K))) [Flat H.X.hom]
  [LocallyOfFinitePresentation H.X.hom] (Y : Over (Spec (CommRingCat.of K))) [ModObj H.X Y]

instance : (fromAction H Y).EssSurj where
  mem_essImage Q := (mem_essImage_iff H Y Q).mpr (geometric_section Q.P)

/-- Over an algebraically closed field the action groupoid is the whole quotient. -/
def geometricEquivalence : Sections H Y ≌ QuotientObject H Y := by
  have : (fromAction H Y).IsEquivalence := {}
  exact (fromAction H Y).asEquivalence

end Geometric

section GeometricFiber

variable {K : Type u} [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ S)

/-- The equivalence in the actual fibre of the quotient pseudofunctor. -/
def geometricFiberEquivalence :
    letI := TwistBaseChange.action t G Z
    Sections ((baseChange t).obj G) ((Over.pullback t).obj Z) ≌
      (quotient G Z).obj (.mk (op (Over.mk t))) := by
  letI := TwistBaseChange.action t G Z
  letI : Flat ((baseChange t).obj G).X.hom :=
    inferInstanceAs (Flat (Limits.pullback.snd G.X.hom t))
  letI : LocallyOfFinitePresentation ((baseChange t).obj G).X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (Limits.pullback.snd G.X.hom t))
  exact (geometricEquivalence ((baseChange t).obj G) ((Over.pullback t).obj Z)).trans
    (ULiftHom.equiv (C := Fiber G Z (Over.mk t)))

end GeometricFiber

end QuotientObject
end Langlands.GroupScheme.FppfTorsor
