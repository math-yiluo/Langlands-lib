import Langlands.Endoscopy.Weighted.FacetCommon
import Langlands.GroupScheme.Lie.Functoriality

/-! # Inclusions of common graded models in specified charts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {W R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {L : Chart S P} {h : S ⊆ R} {j : L.G ⟶ C.G}
  {t : Transport R k} {s : Transport S k}

local notation "K" => SeparableClosure F

namespace Chart.Restricts

/-- The geometric subsystem criterion follows from compatibility of charts. -/
theorem subsystem (hj : C.Restricts L h j) : C.Subsystem S j := by
  refine ⟨h, hj.closed, L.redG, ?_, ?_⟩
  · intro a
    obtain ⟨b, hb, _⟩ := hj.torus a
    exact ⟨L.point b, hb⟩
  · intro X z
    constructor
    · rintro ⟨y, hy⟩ a ha
      obtain ⟨⟨Y, w⟩, rfl⟩ := L.expand.surjective y
      rw [hj.expand] at hy
      have hz : insertRoots h w = z := congrArg Prod.snd (C.expand.injective hy)
      rw [← hz]
      simp [insertRoots, ha]
    · intro hz
      let w : S → K := fun a => z (Set.inclusion h a)
      have hw : insertRoots h w = z := by
        funext a
        by_cases ha : a.val ∈ S
        · simp [insertRoots, ha, w, Set.inclusion]
        · simp [insertRoots, ha, hz a ha]
      exact ⟨L.expand (X, w), by rw [hj.expand, hw]⟩

/-- Geometric toral orbits map into their ambient counterparts. -/
theorem onOrbit (hj : C.Restricts L h j) {X : ToralPoint D B.tameField}
    {y : RationalLie.Space L.G} (hy : L.OnOrbit X y) :
    C.OnOrbit X (Lie.targetMapLinear j F y) := by
  obtain ⟨g, hg⟩ := hy
  refine ⟨g ≫ j.hom.hom, ?_⟩
  have hz : insertRoots h (0 : S → K) = 0 := by funext a; simp [insertRoots]
  have he := lieKernelHomLinear_adjoint j g (L.expand (B.geometricPoint X, 0))
  rw [hg, hj.expand, hz] at he
  exact he.symm.trans (lieKernelHomLinear_map j (Algebra.ofId F K) y)

end Chart.Restricts

variable {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
  {E : Chart R Q} {L' : Chart S Q} {j' : L'.G ⟶ E.G} {w : Words W} {e N : ℕ}

namespace CommonFacets

/-- The transports and both lattice comparisons for the same pair of inclusions. -/
structure Restricts (Z : CommonFacets C E w t e) (Y : CommonFacets L L' w s e)
    (h : S ⊆ R) (j : L.G ⟶ C.G) (j' : L'.G ⟶ E.G) : Prop where
  transport : t.Restricts s h
  left : Z.f.Restricts Y.f h j
  right : Z.g.Restricts Y.g h j'

/-- Retain given subgroup charts on both sides and the original grid. -/
theorem restrict (Z : CommonFacets C E w t e)
    (hD : DescentStatement.{i,x,y,r,u}) (hD' : DescentStatement.{i,x,y,r,u'})
    (hT : SubsystemTransportStatement.{i,x,y,r,u}) (hT' : SubsystemTransportStatement.{i,x,y,r,u'})
    (hL : SubsystemLatticeStatement.{i,x,y,r,u}) (hL' : SubsystemLatticeStatement.{i,x,y,r,u'})
    (hM : CommonModelStatement.{i,x,y,r,u,u'})
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hj : C.Restricts L h j) (hj' : E.Restricts L' h j') :
    ∃ (s : Transport S k) (Y : CommonFacets L L' w s e), Z.Restricts Y h j j' := by
  obtain ⟨s, hs, hl⟩ := hT Z.real hj
  obtain ⟨s', hs', hl'⟩ := hT' Z.real' hj'
  obtain rfl := hs.unique hs'
  obtain ⟨b⟩ := (hD hl).1
  obtain ⟨b'⟩ := (hD' hl').1
  have hf := hL hj Z.f b
  have hg := hL' hj' Z.g b'
  have hn := Z.norm.restrict hj
  have hn' := Z.norm'.restrict hj'
  let Y : CommonFacets L L' w s e :=
    ⟨b, b', hn, hn', hl, hl', Z.pos, Z.tame, hs.grid Z.grid,
       hf.gridded Z.gridded, hg.gridded Z.gridded', fun v d hv => ((hD hl).2 b v d hv).1,
       fun _ hv => (hM hp hr hn hn' hl hl' hv b b').some⟩
  exact ⟨s, Y, hs, hf, hg⟩

/-- Ambient comparison of the images detects comparison in the subgroup. -/
theorem Restricts.compare_iff {Z : CommonFacets C E w t e} {Y : CommonFacets L L' w s e}
    (H : Z.Restricts Y h j j') (v : ToralPoint D ℚ) (d : ℚ) (hv : t.Position v)
    (X : Y.f.lattice v d) (X' : Y.g.lattice v d) :
    Z.compareQuotient v d hv (QuotientAddGroup.mk
      (⟨Lie.targetMapLinear j F X.val, (H.left.lattice v d _).mpr X.property⟩ : Z.f.lattice v d)) =
    QuotientAddGroup.mk
      (⟨Lie.targetMapLinear j' F' X'.val, (H.right.lattice v d _).mpr X'.property⟩ : Z.g.lattice v d) ↔
    Y.compareQuotient v d (H.transport.position hv) (QuotientAddGroup.mk X) = QuotientAddGroup.mk X' := by
  rw [Z.compare_mk_iff, Y.compare_mk_iff]
  have hs := H.transport.position hv
  rw [H.left.reduce_map H.transport v d _ ((Y.model v hs).left.range_eq d).le X,
    H.right.reduce_map H.transport v d _ ((Y.model v hs).right.range_eq d).le X']
  exact (H.transport.include_injective v d).eq_iff

end CommonFacets
end Langlands.Endoscopy.Weighted.Facet
