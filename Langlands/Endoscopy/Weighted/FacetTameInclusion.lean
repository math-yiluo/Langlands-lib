import Langlands.Endoscopy.Weighted.FacetInclusion
import Langlands.Endoscopy.Weighted.FacetTameCommon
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

variable {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
  {E : Chart R Q} {L' : Chart S Q} {j' : L'.G ⟶ E.G} {w : Words W} {e N : ℕ}

namespace TameCommonFacets

/-- The transports and both lattice comparisons for the same pair of inclusions. -/
structure Restricts (Z : TameCommonFacets C E w t e) (Y : TameCommonFacets L L' w s e)
    (h : S ⊆ R) (j : L.G ⟶ C.G) (j' : L'.G ⟶ E.G) : Prop where
  transport : t.Restricts s h
  left : Z.f.Restricts Y.f h j
  right : Z.g.Restricts Y.g h j'

/-- Retain given subgroup charts on both sides and the original grid. -/
theorem restrict (Z : TameCommonFacets C E w t e)
    (hD : DescentStatement.{i,x,y,r,u}) (hD' : DescentStatement.{i,x,y,r,u'})
    (hT : SubsystemTransportStatement.{i,x,y,r,u}) (hT' : SubsystemTransportStatement.{i,x,y,r,u'})
    (hL : SubsystemLatticeStatement.{i,x,y,r,u}) (hL' : SubsystemLatticeStatement.{i,x,y,r,u'})
    (hM : TameCommonModelStatement.{i,x,y,r,u,u'})
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hj : C.Restricts L h j) (hj' : E.Restricts L' h j') :
    ∃ (s : Transport S k) (Y : TameCommonFacets L L' w s e), Z.Restricts Y h j j' := by
  obtain ⟨s, hs, hl⟩ := hT Z.real hj
  obtain ⟨s', hs', hl'⟩ := hT' Z.real' hj'
  obtain rfl := hs.unique hs'
  obtain ⟨b⟩ := (hD hl).1
  obtain ⟨b'⟩ := (hD' hl').1
  have hf := hL hj Z.f b
  have hg := hL' hj' Z.g b'
  have hn := Z.norm.restrict hj
  have hn' := Z.norm'.restrict hj'
  let Y : TameCommonFacets L L' w s e :=
    ⟨b, b', hn, hn', hl, hl', Z.pos, Z.tame, hs.grid Z.grid,
       hf.gridded Z.gridded, hg.gridded Z.gridded', fun v d hv => ((hD hl).2 b v d hv).1,
       fun _ hv ha => (hM hp hr hn hn' hl hl' hv ha b b').some⟩
  exact ⟨s, Y, hs, hf, hg⟩

/-- Ambient comparison of the images detects comparison in the subgroup. -/
theorem Restricts.compare_iff {Z : TameCommonFacets C E w t e} {Y : TameCommonFacets L L' w s e}
    (H : Z.Restricts Y h j j') (v : ToralPoint D ℚ) (d : ℚ) (hv : t.Position v)
    (X : Y.f.lattice v d) (X' : Y.g.lattice v d) :
    Z.compareQuotient v d hv (QuotientAddGroup.mk
      (⟨Lie.targetMapLinear j F X.val, (H.left.lattice v d _).mpr X.property⟩ : Z.f.lattice v d)) =
    QuotientAddGroup.mk
      (⟨Lie.targetMapLinear j' F' X'.val, (H.right.lattice v d _).mpr X'.property⟩ : Z.g.lattice v d) ↔
    Y.compareQuotient v d (H.transport.position hv) (QuotientAddGroup.mk X) = QuotientAddGroup.mk X' := by
  rw [Z.compare_mk_iff, Y.compare_mk_iff]
  have hs := H.transport.position hv
  rw [H.left.reduce_map H.transport v d _ (Y.left_range v d hs).le X,
    H.right.reduce_map H.transport v d _ (Y.right_range v d hs).le X']
  exact (H.transport.include_injective v d).eq_iff

end TameCommonFacets
end Langlands.Endoscopy.Weighted.Facet
