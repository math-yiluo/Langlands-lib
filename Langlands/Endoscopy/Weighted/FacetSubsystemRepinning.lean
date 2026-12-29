import Langlands.Endoscopy.Weighted.FacetSubsystemPlacement
import Langlands.Endoscopy.Weighted.FacetNestedChart
import Langlands.Endoscopy.Weighted.FacetOrbitTests

/-! # Changing the pinning of a subgroup in the same geometric coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj RationalLie GeometricLie Classical

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 180000

variable {D : BasedDatum.{i,x,y}} {W R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
  {j : H ⟶ C.G} {s : Transport S k} {v : ToralPoint D ℚ}

namespace Chart.Placement

variable (b c : C.Placement j) (h : C.Subsystem S j)

/-- The identity of the subgroup identifies the two placed charts. -/
theorem change : (b.chart h).Restricts (c.chart h) (Set.Subset.refl S) (𝟙 H) :=
  (b.restricts h).of_comp (c.restricts h) _ (Category.id_comp j)

/-- Point comparison in the subgroup, retaining every character label. -/
theorem change_point (x : Lie.AffinePoints (b.chart h).p.toSplitPinning.torus.toGrp
    (SeparableClosure F)) :
    ∃ y, (c.chart h).point y = (b.chart h).point x ∧ ∀ χ : D.X,
      Lie.characterValue ((c.chart h).L.weight χ) y =
        Lie.characterValue ((b.chart h).L.weight χ) x := by
  obtain ⟨y, hy, hχ⟩ := (b.change c h).torus x
  refine ⟨y, ?_, hχ⟩
  change (c.chart h).point y ≫ 𝟙 H.X = (b.chart h).point x at hy
  exact (Category.comp_id _).symm.trans hy

theorem change_maxApartment (hb : (b.chart h).MaxApartment) : (c.chart h).MaxApartment := by
  obtain ⟨T, hT, a, ha, he⟩ := hb
  refine ⟨T, hT, a, ha, fun z => ?_⟩
  obtain ⟨x, hx⟩ := he z
  obtain ⟨y, hy, _⟩ := b.change_point c h x
  exact ⟨y, hx.trans hy.symm⟩

theorem root_eq (a : S) : (b.chart h).root a = h.expand (0, Pi.single a 1) :=
  (move_apply b.g (b.raw h a)).symm.trans (b.expand_single h a).symm

/-- The same descent table works after moving the new torus into place. -/
theorem change_realizes (hb : (b.chart h).Realizes s) : (c.chart h).Realizes s where
  torus τ σ hσ x := by
    obtain ⟨y, hy, ey⟩ := c.change_point b h x
    obtain ⟨z, hz, ez⟩ := hb.torus τ σ hσ y
    obtain ⟨u, hu, eu⟩ := b.change_point c h z
    refine ⟨u, ?_, fun χ => ?_⟩
    · rw [← hy, hz, hu]
    · rw [← ey χ, eu, ez]
  tangent := hb.tangent
  multiplier τ σ hσ a := by
    obtain ⟨z, hz, he⟩ := hb.multiplier τ σ hσ a
    refine ⟨z, hz, ?_⟩
    simp only [root_eq] at he ⊢
    exact he
  tame σ hσ a := by
    have he := hb.tame σ hσ a
    simp only [root_eq] at he ⊢
    exact he

/-- Keep the coefficient map, which has the same geometric expansion. -/
def changeCoordinates (f : (b.chart h).Coordinates) : (c.chart h).Coordinates :=
  ⟨f.coords, f.spec⟩

variable {M : Residual s v} {f : (b.chart h).Coordinates}

/-- Keep the compact subgroup and its reduction homomorphism. -/
def changeCompact (U : Compact f M) : Compact (b.changeCoordinates c h f) M where
  K := U.K
  isOpen := U.isOpen
  isCompact := U.isCompact
  red := U.red
  onto := U.onto
  kerOpen := U.kerOpen
  range_eq := U.range_eq
  stable := U.stable
  equivariant := U.equivariant

theorem change_full (U : Compact f M) : (b.changeCompact c h U).Full ↔ U.Full := Iff.rfl

theorem change_support (U : Compact f M) (L : M.Grading) :
    (b.changeCompact c h U).NilpotentSupport L ↔ U.NilpotentSupport L := Iff.rfl

end Chart.Placement

variable {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
  {E : Chart R Q} {H' : GroupScheme (Spec (CommRingCat.of F'))} [IsAffineHom H'.X.hom]
  {j' : H' ⟶ E.G} {w : Words W} {e : ℕ} {t : Transport R k}
  {b : C.Placement j} {b' : E.Placement j'} {h : C.Subsystem S j} {h' : E.Subsystem S j'}

namespace TameCommonFacets

variable (Y : TameCommonFacets (b.chart h) (b'.chart h') w s e)
  (c : C.Placement j) (c' : E.Placement j')

/-- Use either pair of placements in the same common model, preserving the
finite residual group, full compact reductions and weight coordinates. -/
def repin : TameCommonFacets (c.chart h) (c'.chart h') w s e where
  f := b.changeCoordinates c h Y.f
  g := b'.changeCoordinates c' h' Y.g
  norm := Y.norm.restrict (b.change c h)
  norm' := Y.norm'.restrict (b'.change c' h')
  real := b.change_realizes c h Y.real
  real' := b'.change_realizes c' h' Y.real'
  pos := Y.pos
  tame := Y.tame
  grid := Y.grid
  gridded := Y.gridded
  gridded' := Y.gridded'
  finite := Y.finite
  model v hv ha :=
    let U := Y.model v hv ha
    { M := U.M
      left := b.changeCompact c h U.left
      right := b'.changeCompact c' h' U.right
      full := U.full
      full' := U.full'
      graded := by
        intro ht
        obtain ⟨L, hl, hr, hs⟩ := U.graded ht
        exact ⟨L, hl, hr, fun hm => hs (c.change_maxApartment b h hm)⟩ }

theorem repin_reductions (hv : s.Position v)
    (ha : ∀ a : S, ¬ ringChar k ∣ (v (D.datum.root a)).den) :
    ((Y.repin c c').model v hv ha).left.red = (Y.model v hv ha).left.red ∧
      ((Y.repin c c').model v hv ha).right.red = (Y.model v hv ha).right.red :=
  ⟨rfl, rfl⟩

/-- The graph of the quotient comparison is unchanged on representatives. -/
theorem repin_compare (d : ℚ) (hv : s.Position v)
    (X : Y.f.lattice v d) (Z : Y.g.lattice v d) :
    (Y.repin c c').compareQuotient v d hv (QuotientAddGroup.mk
      (show (Y.repin c c').f.lattice v d from X)) = QuotientAddGroup.mk
      (show (Y.repin c c').g.lattice v d from Z) ↔
    Y.compareQuotient v d hv (QuotientAddGroup.mk X) = QuotientAddGroup.mk Z :=
  ((Y.repin c c').compare_mk_iff v d hv X Z).trans (Y.compare_mk_iff v d hv X Z).symm

theorem repin_tests (d : ℚ) (hv : s.Position v) (φ : s.grade v d → ℂ) :
    (Y.repin c c').tests v d hv φ = Y.tests v d hv φ := rfl

private theorem choose_same {α : Type*} {p q : α → Prop}
    (hp : ∃ a, p a) (hq : ∃ a, q a) (he : ∀ a, p a ↔ q a) :
    hp.choose = hq.choose := by
  have e : p = q := funext fun a => propext (he a)
  subst q
  rfl

/-- Even the chosen grading is unchanged, since the two maximal apartment
conditions give equivalent predicates on the same space of gradings. -/
theorem repin_grading {d : ℚ} (ha : s.Admissible v d) :
    (Y.repin c c').grading ha = Y.grading ha := by
  unfold grading
  apply choose_same
  intro L
  constructor
  · rintro ⟨hl, hr, hs⟩
    exact ⟨hl, hr, fun hm => hs (b.change_maxApartment c h hm)⟩
  · rintro ⟨hl, hr, hs⟩
    exact ⟨hl, hr, fun hm => hs (c.change_maxApartment b h hm)⟩

/-- The changed charts still give the original two subgroup inclusions. -/
theorem Restricts.repin {Z : TameCommonFacets C E w t e}
    {Y : TameCommonFacets (b.chart h) (b'.chart h') w s e}
    (r : Z.Restricts Y h.subset j j') (c : C.Placement j) (c' : E.Placement j') :
    Z.Restricts (Y.repin c c') h.subset j j' :=
  ⟨r.transport, ⟨r.left.coords, r.left.lattice, r.left.strict, r.left.leading⟩,
    ⟨r.right.coords, r.right.lattice, r.right.strict, r.right.leading⟩⟩

end TameCommonFacets
end Langlands.Endoscopy.Weighted.Facet
